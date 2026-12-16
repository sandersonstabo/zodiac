#pragma once

#include "boxes.hpp"
#include <random>

namespace surroundings {
struct Sample {
    std::string family,shortText;
    unsigned index,skip;
    Layout plan;
};

inline bool external(unsigned n,unsigned r) {
    return (n<9 || n>14) && (n<r || n>=r+7);
}

inline std::vector<Sample> samples(unsigned iterations) {
    auto x=read_pattern("z13").symbols,y=read_pattern("z32").symbols;
    std::vector<Sample> out;
    auto enter=[&](std::string const& family,unsigned id,std::string const& plaintext,std::string const& order,
                   Key const& key,unsigned r,unsigned i,bool all) {
        auto cost=minimum(x,order,key);
        if (all || cost<=4) out.push_back({family,plaintext,id,cost,Layout(x,order,r,i,key)});
    };
    std::string reference="IAMNOTONOYMIN";
    for (char start:{'A','I'}) {
        unsigned count=0;
        std::string shortText=start=='A'?"A?MNOTONO?MAN":"I?MNOTONO?MIN";
        for (char a='A';a<='Z';++a) for (char b='A';b<='Z';++b) {
            shortText[1]=a;
            shortText[9]=b;
            Key shortKey{};
            if (!assign(shortKey,x,shortText)) throw std::logic_error("Bad short template");
            for (unsigned r=1;r<=26;++r) for (unsigned i=1;i<=27;++i) {
                if (r+7>i && i+6>r) continue;
                Key k=shortKey;
                if (assign(k,y.substr(r-1,7),"RADIANS") && assign(k,y.substr(i-1,6),"INCHES"))
                    enter(start=='A'?"anchor":"near",count++,shortText,y,k,r,i,false);
            }
        }
        if (count!=(start=='A'?27073:31023)) throw std::logic_error("Missing placement");
    }
    std::mt19937 rng(0xec95182au);
    for (unsigned r=15;r<=20;++r) {
        std::vector<unsigned> fixed,open;
        for (unsigned i=0;i<32;++i) if (external(i+1,r)) {
            open.push_back(i);
            if (std::count(y.begin(),y.end(),y[i])==1) fixed.push_back(i);
        }
        Key k{};
        if (!assign(k,x,reference) || !assign(k,y.substr(8,6),"INCHES") ||
            !assign(k,y.substr(r-1,7),"RADIANS")) throw std::logic_error("Inconsistent reference");
        unsigned id=0;
        std::string others;
        for (auto i:fixed) if (!k[y[i]]) others+=y[i];
        if (others.size()+3!=fixed.size()) throw std::logic_error("Wrong number of shared singletons");
        for (auto a:fixed) for (auto b:fixed) for (auto c:fixed) {
            if (a==b || b==c || c==a) continue;
            auto text=y;
            unsigned at=0;
            for (auto q:fixed)
                text[q]=q==a?'E':q==b?'[':q==c?'z':others.at(at++);
            enter("singleton",id++,reference,text,k,r,9,true);
        }
        for (unsigned id=0;id<iterations;++id) {
            auto text=y;
            for (size_t n=open.size();n>1;--n) {
                uint64_t end=(uint64_t{1}<<32)/n*n, draw;
                do draw=rng(); while (draw>=end);
                std::swap(text[open[n-1]],text[open[draw%n]]);
            }
            enter("outside",id,reference,text,k,r,9,true);
        }
    }
    return out;
}
}
