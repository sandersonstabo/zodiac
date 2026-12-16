#pragma once

#include "controls.hpp"
#include <numeric>

namespace intervals {

using Sites=std::array<unsigned,5>;
using Gaps=std::array<unsigned,6>;

inline Gaps gaps(Sites sites) {
    std::ranges::sort(sites);
    Gaps out{sites[0]};
    for (unsigned i=1; i<5; ++i) out[i]=sites[i]-1-sites[i-1];
    out[5]=31-sites[4];
    return out;
}

inline bool forcing(const Gaps& g) {
    for (unsigned j=0; j<5; ++j) {
        unsigned big=g[j]+g[j+1]+1, second=0;
        for (unsigned k=0; k<6; ++k) {
            if (k==j || k==j+1) continue;
            if (g[k]>big) {second=big;big=g[k];}
            else second=std::max(second,g[k]);
        }
        if (big>=19 || (big>=10 && second>=9)) return false;
    }
    return true;
}

inline unsigned freePairs(const Gaps& g) {
    int a=0, b=0, correction=0;
    for (int n:g) {
        int r=std::max(0,n-6), i=std::max(0,n-5), t=std::max(0,n-11);
        a+=r;
        b+=i;
        correction+=t*(t-1)-r*i;
    }
    return a*b+correction;
}

template<class F>
inline void siteSets(F f) {
    for (unsigned a=0; a<28; ++a)
    for (unsigned b=a+1; b<29; ++b)
    for (unsigned c=b+1; c<30; ++c)
    for (unsigned d=c+1; d<31; ++d)
    for (unsigned e=d+1; e<32; ++e) f(Sites{a,b,c,d,e});
}

inline Bits mask(const Sites& sites) {
    Bits out=0;
    for (unsigned p:sites) out|=Bits(1)<<p;
    return out;
}

inline Bits mask(const Layout& layout) {
    return layout.pairs[0]|layout.pairs[1]|layout.pairs[2];
}

inline bool spans(const Layout& layout) {
    Triple lengths;
    for (unsigned i=0; i<3; ++i) {
        Bits pair=layout.pairs[i];
        lengths[i]=31-std::countl_zero(pair)-std::countr_zero(pair);
    }
    std::ranges::sort(lengths);
    return lengths==Triple{8,25,30};
}

struct Compact {
    std::array<std::array<std::array<uint64_t,4>,32>,32> banned{};
    unsigned n=0;

    explicit Compact(const Sites& sites) {
        unsigned occupied=mask(sites);
        placements(7,6,[&](unsigned, unsigned r, unsigned i) {
            if (occupied&((127u<<r)|(63u<<i))) return;
            if (n==64) throw std::invalid_argument("Window mask overflow");
            for (unsigned j=0; j<4; ++j) {
                std::string a="RADIANS", b="INCHES";
                if (j&1) std::ranges::reverse(a);
                if (j&2) std::ranges::reverse(b);
                std::string t(32,' ');
                t.replace(r,7,a);
                t.replace(i,6,b);
                for (unsigned x=0; x<32; ++x)
                for (unsigned y=x+1; y<32; ++y)
                    if (t[x]!=' ' && t[y]!=' ' && t[x]!=t[y]) banned[x][y][j]|=uint64_t(1)<<n;
            }
            ++n;
        });
    }

    auto counts(const Layout& layout) const {
        auto row=[&](Bits p)->const auto& {
            return banned[std::countr_zero(p)][31-std::countl_zero(p)];
        };
        const auto& a=row(layout.pairs[0]);
        const auto& b=row(layout.pairs[1]);
        const auto& c=row(layout.pairs[2]);
        std::array<unsigned,4> result;
        for (unsigned j=0; j<4; ++j) result[j]=n-std::popcount(a[j]|b[j]|c[j]);
        return result;
    }
};
}
