#pragma once

#include "../linkage/model.hpp"

#include <bit>
#include <cstdint>
#include <limits>
#include <string>
#include <tuple>

namespace emission::phrases {
using Text = std::string;
using View = std::string_view;
using Score = std::int64_t;
using Mask = std::uint32_t;
constexpr unsigned maxVariables=26;
constexpr unsigned maxLength=64;
constexpr unsigned maxFactors=2*maxLength;
constexpr Score floorScore=std::numeric_limits<Score>::lowest()/2;
constexpr double scale=1000000.;

inline int value(double probability) {
    if (!(probability>0 && probability<=1.00000001)) throw std::invalid_argument("Expected positive probabilities");
    return int(std::llround(std::log2(probability)*scale));
}

struct Bounds {
    unsigned alphabet, span;
    std::vector<std::vector<int>> tables;

    explicit Bounds(linkage::Model const& model)
        :alphabet(model.base),span(model.degree),tables(span+1) {
        for (unsigned k=1;k<=span;++k) {
            auto& data=tables[k];
            data.resize(linkage::cells(alphabet+1,k));
            unsigned next=0;
            for (unsigned i=0;i<data.size();++i) {
                unsigned code=i, weight=1;
                bool found=false;
                for (unsigned j=0;j<k;++j) {
                    if (code%(alphabet+1)==alphabet) {
                        int best=std::numeric_limits<int>::lowest();
                        for (unsigned l=1;l<=alphabet;++l) best=std::max(best,data[i-l*weight]);
                        data[i]=best;
                        found=true;
                        break;
                    }
                    code/=alphabet+1;
                    weight*=alphabet+1;
                }
                if (!found) data[i]=value(model.probabilities[k][next++]);
            }
            if (next!=model.probabilities[k].size()) throw std::logic_error("Missing table row");
        }
    }

    Score score(View word) const {
        Score total=0;
        unsigned code=0;
        unsigned window=linkage::cells(alphabet+1,span);
        for (unsigned j=0;j<word.size();++j) {
            unsigned a=word[j]-'A';
            if (a>=alphabet) throw std::invalid_argument("Letter outside model");
            code=(code*(alphabet+1)+a)%window;
            total+=tables[std::min(j+1,span)][code];
        }
        return total;
    }
};

struct Reading {
    Bounds const& chain;
    Bounds const* start{};
    Bounds const* stop{};
    Bounds const* shortStop{};
    unsigned alphabet;
    std::uint64_t cuts{};
    std::uint64_t omit{};

    Reading(Bounds const& model):chain(model),alphabet(model.alphabet) {}

    Reading(Bounds const& model,Bounds const& initial,Bounds const* end,Bounds const* brief,std::uint64_t mask)
        :chain(model),start(&initial),stop(end),shortStop(brief),alphabet(model.alphabet),cuts(mask) {
        if (start->alphabet!=alphabet || (stop && stop->alphabet!=alphabet) ||
            (shortStop && shortStop->alphabet!=alphabet)) throw std::invalid_argument("Unequal alphabets");
    }

    template<typename F>
    void each(View word,F emit) const {
        if (cuts==0 && omit==0) {
            emit(chain,word,false);
            return;
        }
        if (word.size()>=64 || (word.size()<63 && cuts>>(word.size()+1)) || omit>>word.size())
            throw std::invalid_argument("Break beyond text");
        unsigned left=0;
        for (unsigned right=1;right<=word.size();++right) {
            bool last=(cuts>>right)&1;
            if ((omit>>(right-1))&1) {
                left=right;
                continue;
            }
            if (!last && right!=word.size() && !((omit>>right)&1)) continue;
            bool first=(cuts>>left)&1;
            View part=word.substr(left,right-left);
            emit(first?*start:chain,part,false);
            if (last && stop) {
                bool whole=first && shortStop && part.size()<=shortStop->span;
                emit(whole?*shortStop:*stop,part,true);
            }
            left=right;
        }
    }

    Score score(View word) const {
        Score total=0;
        each(word,[&](Bounds const& model,View part,bool final) {
            if (!final) total+=model.score(part);
            else {
                auto len=std::min<unsigned>(part.size(),model.span);
                unsigned index=0;
                for (char c:part.substr(part.size()-len)) index=index*(alphabet+1)+(c-'A');
                total+=model.tables[len].at(index);
            }
        });
        return total;
    }
};

struct Instance {
    Text shortText,longText,canonical,costs,stock;
    std::uint64_t count;
};

struct Replacement {
    unsigned site=maxLength;
    char letter{};

    char original(Instance const& q) const {
        return site<q.shortText.size()?q.shortText[site]:q.longText.at(site-q.shortText.size());
    }

    bool possible(Instance const& q) const {
        return site==maxLength || original(q)!=letter;
    }
};

struct Pair {
    Score total,xscore,yscore;
    Text x,y,canonical;

    bool operator==(Pair const&) const =default;
};

inline bool preferred(Pair const& a,Pair const& b) {
    if (a.total!=b.total) return a.total>b.total;
    return std::tie(a.x,a.y)<std::tie(b.x,b.y);
}

struct Best {
    unsigned target;
    std::vector<Pair> top;
    std::uint64_t nodes{},leaves{},cuts{};

    explicit Best(unsigned n) : target(n) {
        if (!n) throw std::invalid_argument("Empty result requested");
        top.reserve(n);
    }

    Score threshold() const {
        return top.size()==target ? top.back().total : floorScore;
    }

    void offer(Pair p) {
        if (p.total<threshold()) return;
        auto pos=std::lower_bound(top.begin(),top.end(),p,preferred);
        if (pos!=top.end() && *pos==p) return;
        if (pos==top.end() && top.size()==target) return;
        top.insert(pos,std::move(p));
        if (top.size()>target) top.pop_back();
    }
};

struct Factor {
    int const* table{};
    unsigned index{}, multiplier{};
    Mask variables{};
};

struct Impact {
    unsigned factor,multiplier;
};

struct Variable {
    unsigned cost{};
    bool inX{};
    unsigned count{};
    std::array<Impact,maxFactors> impacts;
};

struct Option {
    unsigned letter;
    Score score;
};

struct Search {
    Instance const& q;
    Reading first,second;
    Best& best;
    Text x,y;
    unsigned forbidden=maxVariables,excluded=maxVariables;
    unsigned n,alphabet;
    std::array<unsigned,maxVariables> stock{},result{},order{};
    std::array<Variable,maxVariables> variables;
    std::array<Factor,maxFactors> factors;
    unsigned count{};
    Mask held{};
    Score upper{};

    Search(Instance const& input,Reading a,Reading b,bool normalize,Best& destination,Replacement change={})
        :q(input),first(a),second(b),best(destination),x(q.shortText),y(normalize?q.canonical:q.longText),
         n(q.costs=="-"?0:q.costs.size()),alphabet(a.alphabet) {
        if (q.shortText.size()+y.size()>maxLength || first.alphabet!=second.alphabet ||
            q.stock.size()!=alphabet || n>maxVariables || y.empty() || q.longText.empty())
            throw std::invalid_argument("Unrecognized dimensions");
        for (unsigned i=0;i<alphabet;++i) {
            unsigned c=q.stock[i]-'0';
            if (c>9) throw std::invalid_argument("Invalid inventory");
            stock[i]=c;
        }
        for (unsigned j=0;j<n;++j) {
            unsigned d=q.costs[j]-'0';
            if (!d || d>2) throw std::invalid_argument("Invalid demand");
            variables[j].cost=d;
        }
        for (char c:x) {
            unsigned v=c-'a',l=c-'A';
            if (v<n) variables[v].inX=true;
            else if (l<alphabet) held|=1u<<l;
            else throw std::invalid_argument("Invalid short sign");
        }
        if (change.site!=maxLength) {
            if (normalize || !change.possible(q) || unsigned(change.letter-'A')>=alphabet)
                throw std::invalid_argument("Replacement mismatch");
            unsigned v=change.original(q)-'a';
            if (v<n) {
                forbidden=v;
                excluded=change.letter-'A';
            }
            if (change.site<x.size()) x[change.site]=change.letter;
            else y[change.site-x.size()]=change.letter;
        }
        append(first,x,y.size());
        append(second,y,q.longText.size());
        for (unsigned j=0;j<n;++j)
            if (j!=forbidden && !variables[j].count) throw std::invalid_argument("Unused variable");
    }

    void append(Reading const& reading,View text,unsigned weight) {
        reading.each(text,[&](Bounds const& model,View part,bool final) {
            appendPiece(model,part,weight,final);
        });
    }

    void appendPiece(Bounds const& model,View text,unsigned weight,bool final) {
        for (unsigned i=final?text.size()-1:0;i<text.size();++i) {
            unsigned k=std::min(i+1,model.span);
            auto& f=factors[count];
            f.multiplier=weight;
            f.table=model.tables[k].data();
            unsigned stride=1;
            for (unsigned j=0;j<k;++j) {
                char c=text[i-j];
                unsigned v=c-'a';
                if (v<n) {
                    auto& variable=variables[v];
                    if (f.variables&(1u<<v)) variable.impacts[variable.count-1].multiplier+=stride;
                    else variable.impacts[variable.count++]={count,stride};
                    f.variables|=1u<<v;
                    f.index+=alphabet*stride;
                } else {
                    unsigned l=c-'A';
                    if (l>=alphabet) throw std::invalid_argument("Invalid symbol");
                    f.index+=l*stride;
                }
                stride*=alphabet+1;
            }
            upper+=Score(f.table[f.index])*weight;
            ++count;
        }
    }

    void prepare() {
        Mask free=(1u<<n)-1;
        for (unsigned d=0;d<n;++d) {
            unsigned high=0,index=0;
            for (auto bits=free;bits;bits&=bits-1) {
                unsigned v=std::countr_zero(bits);
                auto const& entry=variables[v];
                unsigned utility=entry.cost*8+unsigned(entry.inX)*8;
                for (unsigned j=0;j<entry.count;++j) {
                    auto& f=factors[entry.impacts[j].factor];
                    unsigned rest=std::popcount(f.variables&free);
                    utility+=256/(rest*rest);
                }
                if (utility>high) high=utility,index=v;
            }
            order[d]=index;
            free^=1u<<index;
        }
    }

    Text complete(View word) const {
        Text text(word);
        for (char& c:text) if (unsigned(c-'a')<n) c=char('A'+result[c-'a']);
        return text;
    }

    void save(Score score) {
        ++best.leaves;
        auto literal=complete(q.shortText),actual=complete(q.longText),canonical=complete(y);
        auto sx=first.score(complete(x)),sy=second.score(canonical);
        if (Score(y.size())*sx+Score(q.longText.size())*sy!=score)
            throw std::logic_error("Factor mismatch");
        best.offer({score,sx,sy,std::move(literal),std::move(actual),std::move(canonical)});
    }

    void visit(unsigned depth,Score ceiling,Mask used) {
        ++best.nodes;
        if (depth==n) {
            save(ceiling);
            return;
        }
        unsigned v=order[depth];
        auto const& local=variables[v];
        std::array<Option,maxVariables> choices;
        unsigned size=0;
        auto cutoff=best.threshold();
        for (unsigned c=0;c<alphabet;++c) {
            if ((v==forbidden && c==excluded) || stock[c]<local.cost || (local.inX && (used&(1u<<c)))) continue;
            auto value=ceiling;
            unsigned shift=alphabet-c;
            for (unsigned k=0;k<local.count;++k) {
                auto [index,step]=local.impacts[k];
                auto const& part=factors[index];
                int delta=part.table[part.index-shift*step]-part.table[part.index];
                value+=Score(delta)*part.multiplier;
                if (value<cutoff) break;
            }
            if (value>=cutoff) choices[size++]={c,value};
            else ++best.cuts;
        }
        std::sort(choices.begin(),choices.begin()+size,[](Option l,Option r){return l.score>r.score;});
        for (unsigned j=0;j<size;++j) {
            auto [c,value]=choices[j];
            if (value<best.threshold()) {
                best.cuts+=size-j;
                break;
            }
            unsigned shift=alphabet-c;
            for (unsigned k=0;k<local.count;++k) {
                auto [index,step]=local.impacts[k];
                factors[index].index-=shift*step;
            }
            result[v]=c;
            stock[c]-=local.cost;
            visit(depth+1,value,local.inX ? used|(1u<<c) : used);
            stock[c]+=local.cost;
            for (unsigned k=0;k<local.count;++k) {
                auto [index,step]=local.impacts[k];
                factors[index].index+=shift*step;
            }
        }
    }

    void run() {
        if (upper>=best.threshold()) {
            prepare();
            visit(0,upper,held);
        } else ++best.cuts;
    }
};
}
