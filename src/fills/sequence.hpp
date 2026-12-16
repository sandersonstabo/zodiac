#pragma once

#include "../spacing/lexicon.hpp"
#include <numeric>

namespace phrasing {
using Id=uint32_t;
inline constexpr Id limit=27*27*27*27;

inline Id shortId(std::string_view word) {
    Id result=0;
    for (char c:word) result=27*result+static_cast<Id>(c-'A'+1);
    return result;
}

inline uint64_t join(Id a, Id b) {return (uint64_t(a)<<32)|b;}

struct Count {
    uint32_t books=0,writer=0;

    void add(bool author) {
        if (author) ++writer;
        else ++books;
    }
};

class Text {
    std::unordered_map<std::string,Id> other;
    std::vector<Count> forms;
    std::unordered_map<uint64_t,Count> links;
    Count total;

    Id token(std::string_view word) {
        if (!std::ranges::all_of(word,spacing::capital)) throw std::invalid_argument("Not a token");
        if (word.size()<=4) return shortId(word);
        auto [pos,fresh]=other.try_emplace(std::string(word),static_cast<Id>(forms.size()));
        if (fresh) forms.emplace_back();
        return pos->second;
    }

    void connect(Id a,Id b,bool author) {
        if (b<limit) links[join(a,b)].add(author);
    }

public:
    Text() : forms(limit) {}

    void append(std::string_view line,bool author) {
        Id prior=0,first=0;
        size_t start=0;
        while (start<line.size()) {
            size_t next=line.find(' ',start);
            if (next==line.npos) next=line.size();
            if (next>start) {
                Id current=token(line.substr(start,next-start));
                total.add(author);
                forms[current].add(author);
                if (prior) connect(prior,current,author);
                else first=current;
                prior=current;
            }
            start=next+1;
        }
        if (first) connect(prior,first,author);
    }

    void read(std::filesystem::path const& file,bool writer) {
        std::ifstream stream(file);
        size_t i=0;
        for (std::string line;std::getline(stream,line);++i)
            if (writer || i%97) append(line,writer);
        if (!stream.eof() || i!=(writer ? 7u:1244u)) throw std::invalid_argument("Invalid corpus");
    }

    Id find(std::string_view word) const {
        if (word=="-") return 0;
        if (word.size()<=4) return shortId(word);
        auto pos=other.find(std::string(word));
        return pos==other.end() ? 0 : pos->second;
    }

    friend class Chain;
};

class Chain {
    std::vector<double> marginal;
    std::unordered_map<uint64_t,double> next;

public:
    Chain(Text const& t,double share) : marginal(t.forms.size()) {
        if (share<0 || share>1 || !t.total.books || (share && !t.total.writer))
            throw std::invalid_argument("Invalid word mixture");
        auto mass=[&](Count v) {
            return (1-share)*v.books/t.total.books+(share ? share*v.writer/t.total.writer : 0);
        };
        for (size_t i=0;i<t.forms.size();++i) marginal[i]=mass(t.forms[i]);
        next.reserve(t.links.size());
        for (auto const& [key,v]:t.links)
            if (mass(v)) next.emplace(key,.75*mass(v)/marginal[key>>32]);
    }

    double prob(Id word) const {return marginal[word];}

    double follow(Id a,Id b) const {
        if (!marginal[a]) return marginal[b];
        auto e=next.find(join(a,b));
        return .25*marginal[b]+(e==next.end() ? 0.:e->second);
    }
};

struct Mass {
    double separate{}, adjacent{}, prompted{};

    Mass& operator+=(Mass m) {
        separate+=m.separate;
        adjacent+=m.adjacent;
        prompted+=m.prompted;
        return *this;
    }

    double operator[](unsigned model) const {
        return model==0 ? separate : model==1 ? adjacent : prompted;
    }
};

struct Block {
    Id prior,after;
    bool optional;
};

template<typename Visit>
inline Mass enumerate(Chain const& chain,Block block,std::string_view word,Visit visit) {
    std::array<std::array<Id,5>,4> id{};
    auto n=word.size();
    for (size_t i=0;i<n;++i)
        for (size_t j=i+1;j<=n;++j)
            id[i][j]=id[i][j-1]*27+static_cast<unsigned>(word[j-1]-'A'+1);
    unsigned end=1u<<(n-1);
    Mass result;
    for (unsigned v=0;v<end;++v) {
        unsigned cuts=v|end;
        size_t i=0;
        double a=1,b=1,c=1;
        Id prev=block.prior;
        while (cuts) {
            unsigned j=std::countr_zero(cuts)+1;
            Id z=id[i][j];
            double p=chain.prob(z);
            if (!p) break;
            double q=chain.follow(prev,z);
            a*=p;
            b*=(!i && block.optional) ? p : q;
            c*=q;
            prev=z;
            i=j;
            cuts&=cuts-1;
        }
        if (cuts) continue;
        if (chain.prob(block.after)) {
            double q=chain.follow(prev,block.after);
            a*=chain.prob(block.after);
            b*=q;
            c*=q;
        }
        Mass m{a,b,c};
        result+=m;
        visit(v,m);
    }
    return result;
}

inline Mass sum(Chain const& chain,Block block,std::string_view word) {
    return enumerate(chain,block,word,[](unsigned,Mass){});
}

struct Row {
    std::array<Mass,26> raw, alternatives;
};

inline Row predict(Chain const& chain, Block block,std::string word,size_t unknown) {
    Row r{};

    for (unsigned q=0;q<26;++q) {
        word[unknown]=static_cast<char>('A'+q);
        r.raw[q]=sum(chain,block,word);
        for (size_t i=0;i<word.size();++i) if (i!=unknown) {
            char old=word[i];
            for (char c='A';c<='Z';++c) if (old!=c) {
                word[i]=c;
                r.alternatives[q]+=sum(chain,block,word);
            }
            word[i]=old;
        }
    }
    for (unsigned q=0;q<26;++q)
        for (unsigned k=0;k<26;++k) if (k!=q) r.alternatives[q]+=r.raw[k];
    return r;
}

inline double joint(Row const& x, Row const& y, unsigned a,unsigned b,unsigned context,bool noise) {
    auto u=x.raw[a][context],v=y.raw[b][context];
    return noise ? .7*u*v+(.3/175)*(x.alternatives[a][context]*v+u*y.alternatives[b][context]) : u*v;
}
}
