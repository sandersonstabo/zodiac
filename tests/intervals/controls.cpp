#include "../../src/intervals/controls.hpp"
#include <cassert>
#include <map>
#include <numeric>

using namespace intervals;
using Labels = std::pair<Bits,Bits>;

std::map<Labels,unsigned> brute(std::string_view s, Window w, Histogram demand) {
    std::map<Labels,unsigned> out;
    unsigned mask=(1u<<s.size())-1;
    unsigned half=(1u<<(s.size()/2))-1;
    for (Bits a=mask;; a=(a-1)&mask) {
        if (w==Window::interleaved || !(a&~half))
        for (Bits b=mask^a;; b=(b-1)&(mask^a)) {
            if (w==Window::interleaved || !(b&half)) {
                std::array<std::array<unsigned,2>,256> seen{};
                for (unsigned j=0; j<s.size(); ++j) {
                    auto& loc=seen[static_cast<unsigned char>(s[j])];
                    loc[0]+=(a>>j)&1;
                    loc[1]+=(b>>j)&1;
                }
                Histogram h{};
                bool ok=true;
                for (auto [x,y]:seen) {
                    int k=role(x,y);
                    if (k<0) { ok=false; break; }
                    if (k!=7) ++h[k];
                }
                if (ok && h==demand) out[{a,b}]=0;
            }
            if (!b) break;
        }
        if (!a) break;
    }
    return out;
}

void compare(std::string_view s, Window w, Histogram demand) {
    auto checks=brute(s,w,demand);
    Sampler sampler(s,w,demand);
    assert(sampler.total()==checks.size());
    Random random(1347);
    for (unsigned j=0; j<checks.size()*300; ++j) {
        Bits a=0,b=0;
        sampler.draw(random,[&](Portion p) {
            unsigned n=count13[p.kind];
            for (unsigned i=0; i<n+count32[p.kind]; ++i) {
                Bits bit=1u<<p.locations[i];
                assert(!((a|b)&bit));
                (i<n?a:b)|=bit;
            }
        });
        ++checks.at({a,b});
    }
    for (auto [labels,n]:checks) assert(n>170 && n<450);
}

void windows(const Freedom& f, const Arrangement& x) {
    auto populated=[&](unsigned start,unsigned n){return ((Bits(1)<<n)-1)<<start;};
    Bits shared=0;
    for (unsigned k:x.shared) shared|=Bits(1)<<k;
    unsigned least=5,count=0;
    for (unsigned i=0; i+7<=32; ++i) for (unsigned j=0; j+6<=32; ++j) {
        if (i+10<=32 && j+9<=32 && (i+10<=j || j+9<=i))
            least=std::min(least,unsigned(std::popcount((populated(i,10)|populated(j,9))&shared)));
        if (i+7>j && j+6>i) continue;
        Bits hit=populated(i,7)|populated(j,6);
        if (shared&hit) continue;
        auto at=[&](unsigned k) {return i<=k && k<i+7 ? "RADIANS"[k-i] : "INCHES"[k-j];};
        bool match=true;
        for (Bits p:x.large.pairs)
            if ((p&hit)==p && at(std::countr_zero(p))!=at(31-std::countl_zero(p))) match=false;
        count+=match;
    }
    assert(least==f.minimum(x));
    assert(count==f.freeUnits(x));
}

int main() {
    for (auto mode:{Window::interleaved,Window::halves}) {
        compare("AABCBAACB",mode,{0,1,0,0,1,1,0});
        compare("ABBCAACB",mode,{1,0,0,1,0,0,1});
        compare("AAABCBDDA",mode,{0,0,1,1,0,1,0});
        compare("ABBAACCB",mode,{0,0,1,0,1,0,1});
        compare("ABB",mode,{0,1,0,0,1,1,1});
    }
    Random gen(274);
    Freedom test;
    Route route;
    std::iota(route.begin(),route.end(),0);
    std::shuffle(route.begin(),route.end(),gen);
    auto archive=read_pattern("z408").symbols.substr(0,390);
    for (auto mode:{Window::interleaved,Window::halves}) {
        Sampler sampler(archive,mode);
        for (unsigned trial=0; trial<800; ++trial) {
            Selection s;
            sampler.draw(gen,[&](Portion p) {s.add(p);});
            auto read=[&](auto positions) {
                std::ranges::sort(positions,{},[&](Cell k){return route[k];});
                std::string text;
                for (Cell k:positions) text+=archive[k];
                return text;
            };
            auto actual=arranged(s,route), expected=recorded(read(s.left),read(s.right));
            assert(actual.small.pairs==expected.small.pairs && actual.small.triple==expected.small.triple);
            assert(actual.large.pairs==expected.large.pairs);
            assert(std::ranges::is_permutation(actual.shared,expected.shared));
            windows(test,actual);
            windows(test,shuffled(gen));
        }
    }
}
