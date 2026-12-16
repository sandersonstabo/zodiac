#include "../../src/surroundings/gaps.hpp"
#include "../../src/turns/subsets.hpp"
#include <cassert>
#include <random>

int main() {
    using namespace surroundings;
    std::mt19937 rng(0x9125cafeu);
    for (unsigned i=0;i<6000;++i) {
        unsigned size=1+rng()%10;
        std::string s(rng()%14,' '),t(rng()%18,' ');
        Cycle cycle;
        for (auto text:{&s,&t}) {
            char last=0;
            for (char& c:*text) {
                c=char('A'+rng()%size);
                cycle.add(c,last);
                last=c;
            }
        }
        unsigned cost=shortest(cycle);
        for (unsigned cap:{0u,1u,4u,6u,8u})
            assert(fee(s,t,cap)==std::min(cap+1,cost));
    }
    auto x=read_pattern("z13").symbols,y=read_pattern("z32").symbols;
    for (unsigned i=0;i<2000;++i) {
        Key k{};
        for (char c:y+x) k[c]=char('A'+rng()%26);
        for (unsigned cap:{0u,2u,4u,7u}) {
            unsigned expect=0;
            for (auto const& cycle:projection(k,x,y).cycles) {
                expect+=shortest(cycle);
                if (expect>cap) break;
            }
            assert(minimum(x,y,k,cap)==std::min(cap+1,expect));
        }
    }
}
