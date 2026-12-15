#include "../src/strip.hpp"

#include <cassert>
#include <random>

int main() {
    auto x = read_pattern("z13").symbols, y = read_pattern("z32").symbols;
    auto singletons = alignment::project(y, alignment::Keep::single);
    auto orders = strip::alphabets(singletons);
    for (auto const& order : orders) {
        assert(std::ranges::is_permutation(singletons, order));
        auto projected = strip::translate(x, coupling::shared, order);
        for (size_t i = 0; i < x.size(); ++i)
            if (uppercase(projected[i])) assert(order.at(projected[i] - 'A') == x[i]);
    }
    std::mt19937 rng(7305);
    for (int i = 0; i < 250; ++i) {
        std::shuffle(x.begin(), x.end(), rng);
        auto starts = strip::offsets(x, singletons, '[');
        int high = -1;
        std::vector<size_t> expected;
        for (size_t shift = 0; shift < x.size(); ++shift) {
            int count = 0;
            for (char c : std::string_view("AEMz"))
                count += x[(shift + singletons.find(c)) % 13] == c;
            if (count > high) {
                expected.clear();
                high = count;
            }
            if (count == high) expected.push_back(shift);
        }
        assert(starts == expected);
        int shift = rng() % 13;
        strip::Layout h(x, y, shift);
        for (size_t j = 0; j < singletons.size(); ++j) {
            size_t at = y.find(singletons[j]);
            assert(h.linked[at] == h.merged[(j + shift) % 13]);
            auto shared = x.find(singletons[j]);
            if (shared != std::string::npos) assert(h.linked[at] == h.merged[shared]);
        }
        auto r = Repeats(h.linked);
        std::string proposal(31 + i % 3, 'A');
        for (auto& c : proposal) c += rng() % 5;
        size_t slot = rng() % proposal.size();
        int low = 32;
        for (char c = 'A'; c <= 'Z'; ++c) {
            proposal[slot] = c;
            low = std::min(low, r.with_gap(proposal));
        }
        proposal[slot] = '.';
        assert(strip::minimum(r, proposal) == low);
    }
}
