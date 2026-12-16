#pragma once

#include "groups.hpp"

#include <gmpxx.h>
#include <unordered_set>

namespace emission::channel {
using namespace emission::phrases;
using Mass=std::uint64_t;
inline constexpr Score million=1000000;
inline constexpr unsigned precision=48;

struct Scale {
    std::vector<Mass> fractional;
    static constexpr unsigned bits=192;

    static mpz_class power(mpz_class x,unsigned n,mpz_class const& bias) {
        mpz_class a=mpz_class(1)<<bits;
        while (n) {
            if (n&1) a=(a*x+bias)>>bits;
            x=(x*x+bias)>>bits;
            n>>=1;
        }
        return a;
    }

    Scale():fractional(million) {
        const mpz_class one=mpz_class(1)<<bits,half=one>>1,ceil=one-1;
        mpz_class lo=half,hi=one;
        while (hi-lo>64) {
            mpz_class mid=(hi+lo)>>1;
            if (power(mid,million,ceil)<=half) lo=mid;
            else if (power(mid,million,0)>=half) hi=mid;
            else {
                lo=mid-32;
                hi=mid+32;
                break;
            }
        }
        if (power(lo,million,ceil)>half || power(hi,million,0)<half)
            throw std::logic_error("Root interval not certified");
        mpz_class a=one,b=one;
        for (int i=0;i<million;++i) {
            mpz_class down=a>>(bits-precision),up=b>>(bits-precision);
            if (down!=up || a>b) throw std::logic_error("Inexact likelihood floor");
            fractional[i]=down.get_ui();
            if (i && fractional[i]>fractional[i-1]) throw std::logic_error("Nonmonotone weights");
            a=(a*lo)>>bits;
            b=(b*hi+ceil)>>bits;
        }
        if (fractional[0]!=(Mass(1)<<precision) || fractional.back()<(fractional[0]>>1))
            throw std::logic_error("Unrecognized scale");
    }

    Mass operator()(Score center,Score score) const {
        if (score>center) throw std::logic_error("Exceeded component maximum");
        Score delta=center-score;
        if (delta>(precision+1)*million) return 0;
        return fractional[delta%million]>>(delta/million);
    }
};

struct Contribution {
    Text text;
    Mass total{},same{},largest{};
    unsigned site{};
    char before='-',after='-';
    bool operator==(Contribution const&) const=default;
};

inline bool better(Contribution const& a,Contribution const& b) {
    if (a.total!=b.total) return a.total>b.total;
    return a.text<b.text;
}

struct Values {
    Scale const& weights;
    Bounds const& model;
    unsigned boundary;
    Score peak;
    unsigned letters;

    Contribution evaluate(Text const& text) const {
        if (text.size()>maxLength || text.size()!=letters) throw std::invalid_argument("Shape mismatch");
        auto base=model.alphabet+1;
        unsigned window=linkage::cells(base,model.span);
        std::array<unsigned,maxLength> code;
        std::array<int const*,maxLength> table;
        unsigned state=0;
        Score initial=0;
        for (unsigned i=0;i<letters;++i) {
            unsigned offset=i<boundary?i:i-boundary;
            if (!offset) state=0;
            state=(state*base+text[i]-'A')%window;
            code[i]=state;
            table[i]=model.tables[std::min(model.span,offset+1)].data();
            initial+=table[i][state];
        }
        Contribution r{text};
        r.same=r.total=weights(peak,initial)*letters*(base-2);
        for (unsigned i=0;i<letters;++i) {
            unsigned end=std::min(i+model.span,i<boundary?boundary:letters);
            std::array<Score,maxVariables> scores;
            scores.fill(initial);
            int stride=1;
            for (unsigned j=i;j<end;++j) {
                auto start=table[j]+code[j];
                int original=*start;
                start-=(text[i]-'A')*stride;
                for (unsigned a=0;a<model.alphabet;++a)
                    scores[a]+=start[a*stride]-original;
                stride*=base;
            }
            for (unsigned a=0;a<model.alphabet;++a) {
                if (text[i]=='A'+int(a)) continue;
                auto w=weights(peak,scores[a]);
                r.total+=w;
                if (w>r.largest) {
                    r.largest=w;
                    r.site=i+1;
                    r.before=text[i];
                    r.after=char('A'+a);
                }
            }
        }
        return r;
    }
};

struct List {
    Replacement change;
    unsigned multiplier;
    unsigned depth{};
    Score last=floorScore,maximum=floorScore;
    Mass limit{};
};

struct Mixture {
    Group const& group;
    Bounds const& model;
    Scale const& weights;
    unsigned keep,boundary,letters;
    std::vector<List> lists;
    std::unordered_set<Text> seen;
    std::vector<Contribution> top;
    Score peak=floorScore;
    Mass bound{};
    std::uint64_t nodes{},leaves{},rounds{},generated{};

    Mixture(Group const& q,Bounds const& m,Scale const& w,unsigned n)
        :group(q),model(m),weights(w),keep(n),boundary(q.cases.at(0).shortText.size()),
         letters(boundary+q.cases.at(0).longText.size()) {
        if (!keep || !letters || letters>maxLength || !boundary || letters==boundary)
            throw std::invalid_argument("Invalid observation");
        for (auto const& row:q.cases) {
            if (row.shortText.size()!=boundary || row.longText.size()!=letters-boundary)
                throw std::invalid_argument("Variable observation length");
        }
        lists.push_back({{},letters*(m.alphabet-1)});
        for (unsigned i=0;i<letters;++i) for (unsigned a=0;a<model.alphabet;++a) {
            Replacement r{i,char('A'+a)};
            if (std::any_of(group.cases.begin(),group.cases.end(),[&](auto const& item){return r.possible(item);}))
                lists.push_back({r,1});
        }
    }

    void extend(List& choice,unsigned k,std::vector<Text>& added) {
        Best best(k);
        auto change=choice.change;
        for (auto const& row:group.cases) if (change.possible(row))
            Search(row,model,model,false,best,change).run();
        nodes+=best.nodes;
        leaves+=best.leaves;
        generated+=best.top.size();
        choice.depth=k;
        if (best.top.empty()) return;
        auto longSize=Score(letters-boundary);
        auto high=best.top.front().total/longSize;
        if (choice.maximum!=floorScore && high!=choice.maximum)
            throw std::logic_error("Changed maximum");
        choice.maximum=high;
        peak=std::max(peak,high);
        choice.last=best.top.size()<k?floorScore:best.top.back().total/longSize;
        for (auto const& item:best.top) {
            Text text=item.x+item.y;
            if (seen.insert(text).second) added.emplace_back(std::move(text));
        }
    }

    void add(Contribution candidate) {
        auto pos=std::lower_bound(top.begin(),top.end(),candidate,better);
        if (pos==top.end() && top.size()>=keep) return;
        top.insert(pos,std::move(candidate));
        if (top.size()>keep) top.pop_back();
    }

    void solve() {
        std::vector<Text> added;
        for (auto& choice:lists) extend(choice,keep,added);
        if (peak==floorScore) throw std::logic_error("Empty domain");
        Values score{weights,model,boundary,peak,letters};
        for (;;) {
            ++rounds;
            for (auto& text:added) add(score.evaluate(text));
            added.clear();
            bound=0;
            Mass largest=0;
            bool exhausted=true;
            for (auto& c:lists) {
                c.limit=weights(peak,c.last)*c.multiplier;
                bound+=c.limit;
                largest=std::max(largest,c.limit);
                exhausted&=c.last==floorScore;
            }
            if (exhausted || (top.size()==keep && bound<top.back().total)) break;
            for (auto& c:lists) if (c.last!=floorScore && (!largest || c.limit>=largest/4)) {
                if (c.depth>std::numeric_limits<unsigned>::max()/2) throw std::overflow_error("Too many ties");
                extend(c,c.depth*2,added);
            }
        }
        if (top.empty() || top.front().total<(Mass(1)<<precision))
            throw std::logic_error("Lost component mode");
    }
};
}
