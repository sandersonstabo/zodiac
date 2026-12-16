#include "../../src/turns/relabel.hpp"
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
    auto distinct=Pattern(x).distinct;
    auto draws=arrangements(x,y,3);
    std::string others;
    for (char c='A';c<='Z';++c) if (unitLetters.find(c)==unitLetters.npos) others+=c;
    auto table=std::make_unique<Plane>(x,y);
    for (unsigned trial=0;trial<180;++trial) {
        if (trial>=120 && trial%10==0) {
            y=draws[120+(trial-120)/10].text;
            table=std::make_unique<Plane>(x,y);
        }
        Key k{};
        for (char c:x) k[c]=char('A'+rng()%(4+trial%23));
        unsigned best=7;
        for (unsigned r=0;r+7<=32;++r) for (unsigned i=0;i+6<=32;++i) {
            if (r+7>i && i+6>r) continue;
            auto q=k;
            if (!assign(q,y.substr(r,7),"RADIANS") || !assign(q,y.substr(i,6),"INCHES")) continue;
            auto trialCost=Measures(projection(q,x,y)).low.skips;
            best=std::min({best,6u,trialCost});
        }
        assert(best==table->minimum(k));
        assert(std::min(best,5u)==table->minimum(k,4));
        auto copy=k;
        std::string palette=others;
        std::shuffle(palette.begin(),palette.end(),rng);
        for (char c:distinct) {
            auto i=others.find(k[c]);
            if (i!=others.npos) copy[c]=palette[i];
        }
        assert(signature(copy,distinct)==signature(k,distinct));
        assert(best==table->minimum(copy));
        copy[x[0]]=copy[x[0]]=='R'?'A':'R';
        assert(signature(copy,distinct)!=signature(k,distinct));
    }
}
