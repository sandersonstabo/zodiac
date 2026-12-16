#pragma once

#include "neighbor.hpp"
#include <bit>
#include <unordered_map>

namespace emission::runs {

constexpr std::array<std::string_view,6> variants{"printed","short132","short312","adjacent","distant","across"};
constexpr std::array<std::string_view,6> links{"Nk","NL","AC","0P","KW","0k"};

inline Observation reading(Pair const& p,std::string_view name) {
    auto sites=neighbor::neighborhoods(p,true);
    if (name=="printed") return p.reading();
    if (name=="short132" || name=="short312") return sites[0].observe(p,name.substr(5));
    if (name=="adjacent") return sites[1].observe(p,"213");
    if (name=="distant") return sites[2].observe(p,"321");
    if (name=="across") return sites[3].observe(p,"21");
    throw std::invalid_argument("Unknown reading");
}

constexpr unsigned cells=13*32*12;
constexpr unsigned index(unsigned i,unsigned j,unsigned n) {return (i*32+j)*12+n-2;}

struct Alignments {
    std::array<double,14> longest{};
    std::array<double,cells> runs{};

    template<class X,class Y>
    void add(X const& x,Y const& y,double weight) {
        std::array<unsigned,26> positions{};
        for (unsigned i=0;i<13;++i) positions[x[i]]|=1u<<i;
        unsigned previous=0,best=0;
        std::array<unsigned,14> length{};
        for (unsigned j=32;j--;) {
            unsigned current=positions[y[j]];
            for (unsigned bits=current;bits;bits&=bits-1) {
                unsigned i=std::countr_zero(bits);
                unsigned count=1+((previous>>(i+1)&1u)?length[i+1]:0);
                length[i]=count;
                best=std::max(best,count);
                if (count>1) runs[index(i,j,count)]+=weight;
            }
            previous=current;
        }
        longest[best]+=weight;
    }

    void accumulate() {
        for (unsigned i=0;i<13;++i) for (unsigned j=0;j<32;++j)
            for (unsigned n=13;n>2;--n) runs[index(i,j,n-1)]+=runs[index(i,j,n)];
    }
};

struct Labels {
    std::array<unsigned,maxCells> ids{};
    std::array<std::pair<unsigned,unsigned>,links.size()> pairs{};
    explicit Labels(Observation const& data) {
        if (data.boundary!=13 || data.path.size()!=maxCells)
            throw std::invalid_argument("Expected both complete fragments");
        for (unsigned i=0;i<ids.size();++i) ids[i]=data.path[i].id;
        for (unsigned i=0;i<links.size();++i) {
            auto u=data.labels.find(links[i][0]),v=data.labels.find(links[i][1]);
            if (u==data.labels.npos || v==data.labels.npos) throw std::invalid_argument("Missing aligned sign");
            pairs[i]={u,v};
        }
    }
};

constexpr unsigned encode(auto word,unsigned length) {
    unsigned code=0;
    for (unsigned i=0;i<length;++i) code=26*code+word[i];
    return code;
}

inline std::string decode(unsigned code) {
    std::string word(4,'A');
    for (unsigned i=4;i--;code/=26) word[i]+=code%26;
    return word;
}

struct Block {
    double joint{};
    Alignments align;
    std::array<double,64> patterns{};
    std::array<double,64> include{};
    std::array<double,4> phrase{};
    std::unordered_map<unsigned,double> words;

    void record(Labels const& data,State const& s,double weight) {
        std::array<uint8_t,maxCells> letters;
        for (unsigned i=0;i<maxCells;++i) letters[i]=s.key[data.ids[i]]/width;
        auto x=letters.data(),y=x+13;
        align.add(x,y,weight);
        unsigned bits=0;
        for (unsigned i=0;i<links.size();++i) {
            auto [a,b]=data.pairs[i];
            if (s.key[a]/width==s.key[b]/width) bits|=1u<<i;
        }
        patterns[bits]+=weight;
        if (std::equal(x+9,x+13,y+6)) words[encode(x+9,4)]+=weight;
        if (std::equal(x,x+5,y+25)) {
            static constexpr std::array<uint8_t,5> ofthe{'O'-'A','F'-'A','T'-'A','H'-'A','E'-'A'};
            bool of=std::equal(x,x+5,ofthe.begin());
            bool last=std::equal(x+9,x+13,y+6);
            phrase[2*last+of]+=weight;
        }
    }

    void finish() {
        align.accumulate();
        include=patterns;
        for (unsigned bit=1;bit<64;bit*=2) for (unsigned i=0;i<64;++i)
            if (!(bit&i)) include[i]+=include[bit|i];
        auto check=[](double a,double b){
            if (!std::isfinite(a+b) || std::abs(a-b)>1.e-9) throw std::logic_error("Invalid run totals");
        };
        check(1,include[0]);
        check(1,std::accumulate(align.longest.begin(),align.longest.end(),0.));
        check(align.runs[index(1,26,3)],include[2]);
        check(align.runs[index(0,25,5)],include[14]);
        check(align.runs[index(0,25,6)],include[30]);
        check(std::accumulate(phrase.begin(),phrase.end(),0.),include[14]);
        double last=0;
        for (auto const& [word,p]:words) last+=p;
        check(last,align.runs[index(9,6,4)]);
    }
};

struct Estimate {
    double mean,se,first,second,peak;
};

struct Summary {
    std::vector<Block> blocks;
    Batches total;
    std::array<Batches,2> halves;
    explicit Summary(unsigned n):blocks(n) {
        if (n<2 || n%2) throw std::invalid_argument("Expected paired groups");
    }
    void finish() {
        for (unsigned i=0;i<blocks.size();++i) {
            auto& b=blocks[i];
            b.finish();
            if (!(b.joint>0) || !std::isfinite(b.joint)) throw std::logic_error("Invalid mass");
            total.add(b.joint);
            halves[i%2].add(b.joint);
        }
    }

    Estimate measure(auto pick) const {
        double mass[2]{},peak=0;
        for (unsigned i=0;i<blocks.size();++i) {
            auto const& b=blocks[i];
            double term=b.joint*pick(b);
            mass[i%2]+=term;
            peak=std::max(peak,term);
        }
        auto sum=mass[0]+mass[1];
        if (!sum) return {};
        double p=sum/total.sum,square=0;
        for (auto const& b:blocks) {
            double r=b.joint*(pick(b)-p);
            square+=r*r;
        }
        return {p,std::sqrt(square*total.n/(total.n-1))/total.sum,mass[0]/halves[0].sum,
                mass[1]/halves[1].sum,peak/sum};
    }

    std::vector<unsigned> leading(unsigned keep) const {
        std::unordered_map<unsigned,double> totals;
        for (auto const& b:blocks) for (auto const& [code,p]:b.words) totals[code]+=b.joint*p;
        std::vector<unsigned> ids;
        for (auto const& [code,p]:totals) if (p>0) ids.push_back(code);
        keep=std::min(keep,unsigned(ids.size()));
        std::partial_sort(ids.begin(),ids.begin()+keep,ids.end(),[&](unsigned a,unsigned b){
            return totals.at(a)==totals.at(b)?a<b:totals.at(a)>totals.at(b);
        });
        ids.resize(keep);
        return ids;
    }
};
}
