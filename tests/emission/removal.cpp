#include "../../src/emission/removal.hpp"
#include <cassert>
#include <set>

using namespace emission;
using namespace emission::removal;

int main() {
    auto pair=examples("target",1).at(0);
    std::set<std::string> patterns;
    auto original=pair.reading();
    for (auto ranks:orders) for (unsigned mask=0;mask<32;++mask) {
        Selection trial{mask,std::string(ranks)};
        auto data=trial.apply(pair);
        assert(patterns.insert(neighbor::fingerprint(data)).second);
        for (unsigned i=0;i<32;++i) {
            for (unsigned j=0;j<32;++j)
                assert((data.path[13+i].id==data.path[13+j].id)==(pair.y[i]==pair.y[j]));
            auto at=links.find(pair.y[i]);
            bool shared=at!=links.npos && (mask>>at&1u);
            assert((data.path[13+i].id<8)==shared);
            if (shared) assert(data.labels[data.path[13+i].id]==pair.y[i]);
        }
        if (mask==31 && ranks=="123") assert(neighbor::fingerprint(data)==neighbor::fingerprint(original));
    }
    auto data=Selection{31,"312"}.apply(pair);
    Wheels w(.3);
    Counts sizes{};
    sizes.fill(2);
    State state(w,sizes,26);
    std::vector<Block> batches;
    for (unsigned i=0;i<4;++i) {
        auto& b=batches.emplace_back(true);
        b.x=1;
        b.both=i+1;
        state.key.fill(0);
        if (i&1u) {
            std::string text="OFTHECENTERON";
            for (unsigned j=0;j<13;++j) state.key[data.path[j].id]=(text[j]-'A')*width;
            for (unsigned j=0;j<5;++j) state.key[data.path[38+j].id]=(text[j]-'A')*width;
        }
        b.hist.record(data,state,1.);
    }
    Summary total(batches);
    for (auto i:{opening,opening+1,opening+2,triples+26*10+17}) {
        auto p=total.predictions.at(i);
        assert(p.left==0 && p.right==1 && std::abs(p.estimate-.6)<1.e-14);
        assert(std::abs(p.se-std::sqrt(4./3.*6.8)/10)<1.e-14);
    }
    auto code=(17*26+14)*26+13;
    assert(triple(code)=="RON");
    assert(total.predictions[code].estimate==.6);
    assert(total.predictions[opening+3].estimate==.4);
}
