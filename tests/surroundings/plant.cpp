#include "../../src/surroundings/plant.hpp"
#include <cassert>
#include <set>

using namespace surroundings;

bool includes(Cells const& domain,Cells const& text) {
    for (size_t i=0;i<19;++i) if ((domain[i]&text[i])!=text[i]) return false;
    return true;
}

int main() {
    Cells grid{};
    grid.fill(letter('A'));
    grid[1]=letter('X')|letter('Y')|letter('Z');
    grid[3]=letter('C')|letter('D');
    grid[7]=alphabet;
    std::set<Cells> seen;
    for (Size i=0;i<size(grid);++i) {
        auto point=element(grid,i);
        assert(includes(grid,point));
        assert(size(point)==1);
        assert(seen.insert(point).second);
    }
    Random rng(71719);
    auto truth=from("ABCDEFGHIJKLMNOPQRS");
    for (unsigned r=15;r<=20;++r) {
        Template sample(r);
        for (unsigned i=0;i<120;++i) {
            auto point=sample.at(i==0?0:i==1?sample.volume-1:rng.index(sample.volume));
            assert(size(point)==1);
            auto map=conditioned(rng,point,truth);
            assert(transform(point,map)==truth);
            for (auto const& row:map) {
                Bits unionOf=0;
                for (Bits b:row) {
                    assert(std::has_single_bit(b));
                    unionOf|=b;
                }
                assert(unionOf==alphabet);
            }
            unsigned count=0;
            for (auto const& box:sample.boxes) {
                auto modified=transform(box,map);
                assert(size(modified)==size(box));
                assert(includes(box,point)==includes(modified,truth));
                count+=includes(modified,truth);
            }
            assert(count==1);
        }
    }
}
