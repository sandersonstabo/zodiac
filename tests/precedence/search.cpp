#include "../../src/precedence/search.hpp"
#include <cassert>
#include <random>

int main() {
    using namespace precedence;
    std::mt19937 rng(82399);
    auto x=read_pattern("z13").symbols,y=read_pattern("z32").symbols;
    auto bases=profiles(x);
    for (bool reversed:{false,true}) {
        auto plans=layouts(y,reversed);
        std::shuffle(plans.begin(),plans.end(),rng);
        unsigned comparisons=0;
        for (unsigned j=0;j<400;++j) {
            auto const& p=plans.at(j);
            auto all=scan(p,bases,x,y,[&](unsigned index,Key const& key,unsigned cost) {
                if (rng()%117) return;
                assert(key['E']=='A'+int(index/26%26));
                assert(key['[']=='A'+int(index%26));
                auto full=p.key;
                for (char c:x) {
                    assert(full[c]==0 || full[c]==key[c]);
                    full[c]=key[c];
                }
                assert(surroundings::minimum(x,y,full,5)==cost);
                auto extended=fill(full,x,y);
                assert(surroundings::minimum(x,y,extended,5)==cost);
                unsigned verified=0;
                for (auto const& cycle:projection(extended,x,y).cycles) {
                    if (cycle.signs.size()>10) {
                        verified=cost;
                        break;
                    }
                    verified+=shortest(cycle);
                }
                assert(std::min(6u,verified)==cost);
                ++comparisons;
            });
            std::array<size_t,3> expect{};
            for (auto const& [key,d]:bases) {
                bool possible=true;
                for (char c:x) if (p.key[c] && key[c] && p.key[c]!=key[c]) possible=false;
                if (possible) expect[d]+=(p.key['E']?1:26)*(p.key['[']?1:26);
            }
            for (unsigned d=0;d<3;++d)
                assert(std::accumulate(all.counts[d].begin(),all.counts[d].end(),size_t{})==expect[d]);
        }
        assert(comparisons>1000);
    }
}
