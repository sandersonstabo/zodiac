#pragma once

#include "marginal.hpp"

namespace emission {
inline Distances accumulated(linkage::Model const& p,std::string_view cue,Anchors const& anchors) {
    if (anchors.first.size()!=3 || anchors.last.size()!=3)
        throw std::invalid_argument("Two three-letter anchors required");
    unsigned n=p.base,modulus=linkage::cells(n,p.degree-1);
    unsigned start=0;
    for (char c:cue) {
        if (c<'A' || c>='A'+p.base) throw std::invalid_argument("Unsupported prefix");
        start=(start*n+c-'A')%modulus;
    }
    std::vector<Distances> state(modulus),next(modulus);
    state[start][0][0]=1;
    for (unsigned i=0;i<13;++i) {
        unsigned span=std::min<size_t>(cue.size()+i+1,p.degree);
        unsigned a=std::clamp<int>(int(i)-3,0,3),b=std::clamp<int>(int(i)-10,0,3);
        auto const& prob=p.probabilities[span];
        std::fill(next.begin(),next.end(),Distances{});
        auto size=prob.size()/n;
        for (size_t k=0;k<size;++k) for (unsigned c=0;c<n;++c) {
            unsigned da=i>=3 && i<6 && c+'A'!=anchors.first[i-3];
            unsigned db=i>=10 && c+'A'!=anchors.last[i-10];
            auto& dest=next[(k*n+c)%modulus];
            auto q=prob[k*n+c];
            for (unsigned j=0;j<=a;++j) for (unsigned r=0;r<=b;++r)
                dest[j+da][r+db]+=q*state[k][j][r];
        }
        state.swap(next);
    }
    Distances out{};
    for (auto const& block:state) for (unsigned j=0;j<4;++j) for (unsigned k=0;k<4;++k)
        out[j][k]+=block[j][k];
    return out;
}
}
