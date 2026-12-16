#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

namespace runs::endpoints {

using Bits = std::uint64_t;
using Positions = std::array<int,6>;
using Pairing = std::array<int,6>;
using Counts = std::array<int,6>;
inline constexpr Positions target{0,1,5,13,25,31};
inline constexpr Pairing order{4,5,3,2,0,1};
inline constexpr std::array names{"exact","length31","length32","length33","near","swapOnly"};

inline std::vector<Pairing> pairings() {
    std::vector<Pairing> all;
    auto visit=[&](auto&& self,Pairing p) -> void {
        const int a=std::find(p.begin(),p.end(),-1)-p.begin();
        if(a==6) {
            all.push_back(p);
            return;
        }
        for(int b=a+1;b<6;++b) if(p[b]<0) {
            p[a]=b;
            p[b]=a;
            self(self,p);
            p[a]=p[b]=-1;
        }
    };
    visit(visit,{-1,-1,-1,-1,-1,-1});
    return all;
}

struct Equalities {
    int n;
    int stride;
    std::vector<Bits> mask;

    Equalities(const std::vector<std::string>& list,int length):
        n(length),stride(std::max(1,int((list.size()+511)/512))*8),mask(n*n*stride) {
        for(size_t k=0;k<list.size();++k) {
            const auto& word=list[k];
            if(word.size()!=n) throw std::invalid_argument("Unexpected text length");
            for(int i=0;i<n;++i) for(int j=0;j<i;++j) if(word[i]==word[j]) {
                mask[(n*i+j)*stride+k/64]|=Bits(1)<<(k%64);
            }
        }
    }

    const Bits* equal(int i,int j) const {
        assert(0<=i && i<n && 0<=j && j<n && i!=j);
        return mask.data()+(n*std::max(i,j)+std::min(i,j))*stride;
    }
};

struct Check {
    const Bits* a;
    const Bits* b;
    const Bits* c;

    Bits operator()(int j) const {
        return a[j]&b[j]&c[j];
    }
};

inline Check compare(const Equalities& eq,const Positions& loc,const Pairing& p) {
    std::array<const Bits*,3> tests;
    int t=0;
    for(int j=0;j<6;++j) if(j<p[j]) tests[t++]=eq.equal(loc[j],loc[p[j]]);
    return {tests[0],tests[1],tests[2]};
}

inline int extra(const Equalities& eq,const Positions& loc,const Pairing& p) {
    std::array<std::array<const Bits*,2>,6> checks;
    for(int inserted=0;inserted<6;++inserted) {
        int t=0;
        for(int j=0;j<6;++j) if(j<p[j] && j!=inserted && p[j]!=inserted) {
            const int a=loc[j]-(j>inserted);
            const int b=loc[p[j]]-(p[j]>inserted);
            checks[inserted][t++]=eq.equal(a,b);
        }
    }
    int count=0;
    #pragma omp simd reduction(+:count)
    for(int j=0;j<eq.stride;++j) {
        Bits valid=0;
        for(const auto& q:checks) valid|=q[0][j]&q[1][j];
        count+=std::popcount(valid);
    }
    return count;
}

inline int missing(const Equalities& eq,Positions loc,const Pairing& p) {
    std::array<Check,7> checks;
    checks[0]=compare(eq,loc,p);
    for(int k=0;k<6;++k) {
        ++loc[5-k];
        checks[k+1]=compare(eq,loc,p);
    }
    int count=0;
    #pragma omp simd reduction(+:count)
    for(int j=0;j<eq.stride;++j) {
        Bits valid=0;
        for(const auto& q:checks) valid|=q(j);
        count+=std::popcount(valid);
    }
    return count;
}

inline std::array<int,3> equal_length(const Equalities& eq,Positions loc,const Pairing& p) {
    const auto test=compare(eq,loc,p);
    std::array<Check,5> swaps;
    swaps.fill(test);
    int n=0;
    for(int k=0;k<5;++k) if(loc[k+1]==loc[k]+1 && p[k]!=k+1) {
        std::swap(loc[k],loc[k+1]);
        swaps[n++]=compare(eq,loc,p);
        std::swap(loc[k],loc[k+1]);
    }
    int exact=0,near=0,only=0;
    #pragma omp simd reduction(+:exact,near,only)
    for(int j=0;j<eq.stride;++j) {
        const auto a=test.a[j],b=test.b[j],c=test.c[j];
        const auto replace=(a&b)|((a|b)&c);
        Bits swapped=0;
        for(const auto& q:swaps) swapped|=q(j);
        exact+=std::popcount(a&b&c);
        near+=std::popcount(replace|swapped);
        only+=std::popcount(swapped&~replace);
    }
    return {exact,near,only};
}

struct Search {
    Equalities shorter;
    Equalities same;
    Equalities longer;

    explicit Search(const std::array<std::vector<std::string>,3>& sets):
        shorter(sets[0],31),same(sets[1],32),longer(sets[2],33) {}

    Counts operator()(const Positions& x,const Pairing& p) const {
        const int a=extra(shorter,x,p);
        const auto [exact,b,swap]=equal_length(same,x,p);
        const int c=missing(longer,x,p);
        return {exact,a,b,c,a+b+c,swap};
    }
};

}
