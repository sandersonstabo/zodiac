#include "../src/alignment.hpp"

#include <cassert>
#include <random>

namespace {
alignment::Match reference(alignment::Collection const& c, alignment::Locations const& p) {
    alignment::Match state{};
    for (auto const& t : c.forms) {
        int score = 0, near = 0;
        for (int i = 0; i < 5; ++i) {
            int column = c.position(t, p[i]);
            bool ok = false;
            for (int d : {-1, 0, 1}) {
                int n = static_cast<int>(t.pattern.size());
                if (t.pattern.at((n + (column + d) * t.delta + t.offset) % n) == coupling::shared[i]) {
                    score += d == 0;
                    ok = true;
                }
            }
            near += ok;
        }
        state.four |= score >= 4;
        state.tight |= score >= 4 && near == 5;
        state.five |= score == 5;
    }
    return state;
}
}

int main() {
    auto x = read_pattern("z13").symbols, y = read_pattern("z32").symbols;
    std::mt19937 rng(28133);
    std::string word = "FEDEBCAC";
    assert(alignment::project(word, alignment::Keep::first) == "FEDBCA");
    assert(alignment::project(word, alignment::Keep::last) == "FDEBAC");
    assert(alignment::project(word, alignment::Keep::single) == "FDBA");
    for (bool broad : {false, true}) {
        for (int depth : {0, 1, 2}) {
            alignment::Collection c(x, y, depth, broad);
            alignment::Masks<14> masks(c);
            std::array<int, 26> slots;
            std::iota(slots.begin(), slots.end(), 0);
            auto actual = c.observed();
            assert(masks.assess(actual) == reference(c, actual));
            for (int trial = 0; trial < 470; ++trial) {
                std::shuffle(slots.begin(), slots.end(), rng);
                alignment::Locations p;
                std::copy_n(slots.begin(), p.size(), p.begin());
                assert(masks.assess(p) == reference(c, p));
            }
        }
    }
}
