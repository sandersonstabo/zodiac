#include "../../src/intervals/sets.hpp"
#include <cassert>

using namespace intervals;

unsigned clear(const Sites& set,unsigned a,unsigned b) {
    unsigned count=0;
    for (unsigned i=0;i+a<=32;++i) for (unsigned j=0;j+b<=32;++j) {
        if (i+a>j && j+b>i) continue;
        bool outside=true;
        for (unsigned k:set) outside&=!(i<=k && k<i+a) && !(j<=k && k<j+b);
        count+=outside;
    }
    return count;
}

unsigned direct(const Sites& sites, const Layout& pairs, unsigned variant) {
    std::string s="RADIANS", t="INCHES";
    if (variant&1) std::ranges::reverse(s);
    if (variant&2) std::ranges::reverse(t);
    unsigned n=0;
    for (unsigned r=0; r<26; ++r)
    for (unsigned i=0; i<27; ++i) {
        if (r+7>i && i+6>r) continue;
        std::array<char,32> cells{};
        std::copy(s.begin(),s.end(),cells.begin()+r);
        std::copy(t.begin(),t.end(),cells.begin()+i);
        if (std::ranges::any_of(sites,[&](unsigned p){return cells[p];})) continue;
        bool ok=true;
        for (Bits x:pairs.pairs) {
            char first=0;
            for (unsigned p=0;p<32;++p) if (((x>>p)&1) && cells[p]) {
                if (!first) first=cells[p];
                ok&=first==cells[p];
            }
        }
        n+=ok;
    }
    return n;
}

int main() {
    Random gen(713495);
    Freedom verify;
    unsigned checked=0;
    siteSets([&](Sites sites) {
        auto g=gaps(sites);
        assert(forcing(g)==(verify.minimum({{},{},sites})>=2));
        unsigned k=freePairs(g);
        if (!forcing(g) || k<38) return;
        ++checked;
        std::shuffle(sites.begin(),sites.end(),gen);
        assert(g==gaps(sites));
        assert(clear(sites,7,6)==k);
        Compact c(sites);
        assert(c.n==k);
        std::vector<unsigned> free;
        for (unsigned i=0; i<32; ++i) if (!((mask(sites)>>i)&1)) free.push_back(i);
        for (unsigned j=0; j<3; ++j) {
            std::shuffle(free.begin(),free.end(),gen);
            Layout l;
            for (unsigned p=0; p<3; ++p)
                l.pairs[p]=(1u<<free[2*p])|(1u<<free[2*p+1]);
            auto values=c.counts(l);
            for (unsigned p=0; p<4; ++p) assert(direct(sites,l,p)==values[p]);
        }
    });
    assert(checked>0);
    for (unsigned j=0; j<2000; ++j) {
        auto s=shuffled(gen).shared;
        assert(clear(s,7,6)==freePairs(gaps(s)));
    }
}
