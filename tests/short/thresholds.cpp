#include "../../src/short/thresholds.hpp"
#include "../../src/rotation/edits.hpp"
#include <cassert>
#include <random>

using namespace shortwords;

int main() {
    Thresholds engine(units::actual());
    engine.build();
    auto const& layout = engine.layout;
    Region common("common",layout.x,layout.y);
    edits::Model verify(layout.x,layout.y);
    std::mt19937 generator(193861);
    std::array<unsigned,9> checks{};
    unsigned remaining = 9;
    for (unsigned trial = 0; trial < sequenceCount && remaining; ++trial) {
        auto v = letters((uint64_t(trial)*155921+4869)%sequenceCount);
        common.each(v,[&](Domain const& options) {
            engine.each(v,options,[&](Domain const& row, unsigned cost) {
                if (checks.at(cost) >= 15) return;
                Domain choice{};
                for (unsigned j = 0; j < 4; ++j) {
                    auto allowed = row[j];
                    for (unsigned n = generator()%std::popcount(allowed); n; --n) allowed &= allowed-1;
                    choice[j] = 1u<<std::countr_zero(allowed);
                }
                std::string reading;
                for (auto c : expand(v,choice)) reading += char('A'+std::countr_zero(c));
                auto left = edits::read(reading);
                int best = 14;
                for (auto const& placements : layout.positions) for (auto const& p : placements) {
                    if (!best) break;
                    auto words = edits::combine(left,edits::read(p.text,13));
                    auto test = verify.minimum(words,best-1,edits::single(13)-1);
                    best = std::min(best,test.changes);
                }
                assert(best==int(cost));
                if (++checks[cost]==15) --remaining;
            });
        });
    }
    assert(!remaining);
}
