#include "../../src/short/sites.hpp"
#include "../../src/rotation/edits.hpp"
#include <cassert>
#include <random>

using namespace shortwords;

int main() {
    SitesIndex index(units::actual());
    std::vector<units::Layout> alternatives;
    for (auto const& v : index.words) alternatives.push_back(v.positions(index.layout));
    auto const& layout = index.layout;
    Region common("common",layout.x,layout.y);
    edits::Model verify(layout.x,layout.y);
    std::mt19937 generator(2647);
    std::array<unsigned,49> positive{},negative{};
    unsigned trials = 0;
    auto tryPoint = [&](Values const& v, Domain const& row, Sites mask) {
        Domain choice{};
        for (unsigned j = 0; j < 4; ++j) {
            auto allowed = row[j];
            for (unsigned n = generator()%std::popcount(allowed); n; --n) allowed &= allowed-1;
            choice[j] = 1u<<std::countr_zero(allowed);
        }
        std::string reading;
        for (auto c : expand(v,choice)) reading += char('A'+std::countr_zero(c));
        auto left = edits::read(reading);
        for (unsigned j = 0; j < alternatives.size(); ++j) {
            bool found = false;
            for (auto const& order : alternatives[j].positions) {
                if (found) break;
                for (auto const& placement : order) {
                    auto words = edits::combine(left,edits::read(placement.text,13));
                    if (verify.minimum(words,0,edits::single(13)-1).changes==0) {
                        found = true;
                        break;
                    }
                }
            }
            assert(found==bool(mask&(Sites{1}<<j)));
            ++(found ? positive : negative).at(j);
        }
    };
    for (unsigned i = 0; i < 400 && trials < 110; ++i) {
        auto v = letters((i*181523+514)%sequenceCount);
        std::vector<Marked> boxes;
        common.each(v,[&](Domain const& d) {
            index.each(v,d,[&](Domain const& part, Sites mask) {
                boxes.push_back({part,mask});
            });
        });
        if (boxes.empty()) continue;
        auto const& sample = boxes[generator()%boxes.size()];
        tryPoint(v,sample.box,sample.marks);
        ++trials;
    }
    assert(trials==110);
    assert(std::ranges::min(positive)>0 && std::ranges::min(negative)>0);
}
