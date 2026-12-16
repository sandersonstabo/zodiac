#include "../../src/short/swap.hpp"
#include <cassert>
#include <random>

using namespace shortwords;

int main() {
    std::mt19937 rng(194);
    for (unsigned trial = 0; trial<100; ++trial) {
        Union legal, paired;
        for (unsigned i = 0; i<5; ++i) {
            Domain d;
            for (auto& x : d) x = 1+rng()%15;
            legal.add(d);
            for (auto& x : d) x &= 1+rng()%15;
            if (volume(d)) paired.add(d);
        }
        std::vector<Selection> input;
        for (auto d : legal.disjoint) input.push_back({d,Coverage::common});
        for (auto d : paired.disjoint) input.push_back({d,Coverage::units});
        auto out = contrast(input);
        for (unsigned i = 0; i<256; ++i) {
            auto inside = [&](Domain const& d, bool flip) {
                for (unsigned j = 0; j<4; ++j) {
                    unsigned k = flip && (j==1 || j==2) ? 3-j : j;
                    if (!(d[j] & (1u << (i>>(k*2)&3)))) return false;
                }
                return true;
            };
            auto any = [&](Union const& u, bool flip) {
                return std::ranges::any_of(u.disjoint,[&](auto d){return inside(d,flip);});
            };
            for (unsigned f = 0; f<2; ++f) {
                std::array<bool,3> expected{
                    any(legal,f) && !any(legal,!f),
                    any(paired,f) && !any(legal,!f),
                    any(paired,f) && any(legal,!f) && !any(paired,!f)
                };
                for (unsigned j = 0; j<3; ++j) {
                    auto n = std::ranges::count_if(out,[&](auto const& a){return a.includes(2*j+f) && inside(a.domain,false);});
                    assert(n==expected[j]);
                }
            }
        }
    }
}
