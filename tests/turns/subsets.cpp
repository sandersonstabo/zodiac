#include "../../src/turns/subsets.hpp"
#include <cassert>
#include <random>
#include <memory>

int main() {
    using namespace turns;
    std::mt19937 rng(123069);
    for (unsigned size=2;size<=8;++size) for (unsigned trial=0;trial<100;++trial) {
        Cycle c;
        c.signs=std::string("ABCDEFGH").substr(0,size);
        for (unsigned j=0,n=rng()%24;j<n;++j)
            c.steps.push_back({(unsigned char)c.signs[rng()%size],(unsigned char)c.signs[rng()%size]});
        assert(shortest(c)==solve(c).bySkip.minimum);
    }
    auto x=read_pattern("z13").symbols,y=read_pattern("z32").symbols;
    auto table=std::make_unique<Plane>(x,y);
    for (unsigned trial=0;trial<120;++trial) {
        Key k{};
        for (char c:x) k[c]=char('A'+rng()%(4+trial%23));
        unsigned best=6;
        for (unsigned r=0;r+7<=32;++r) for (unsigned i=0;i+6<=32;++i) {
            if (r+7>i && i+6>r) continue;
            auto q=k;
            if (!assign(q,y.substr(r,7),"RADIANS") || !assign(q,y.substr(i,6),"INCHES")) continue;
            auto trialCost=Measures(projection(q,x,y)).low.skips;
            best=std::min(best,trialCost);
        }
        assert(best==table->minimum(k));
    }
}
