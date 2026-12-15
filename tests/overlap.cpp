#include "../src/overlap.hpp"

#include <cassert>
#include <bit>
#include <random>

int main() {
    std::mt19937 gen(20261215);
    for (int n = 1; n <= 8; ++n) {
        std::vector<int> items(n);
        std::iota(items.begin(), items.end(), 0);
        for (int trial = 0; trial < 20; ++trial) {
            std::string a(n, 'A'), b(n, 'A');
            for (auto& c : a) c += gen() % 4;
            for (auto& c : b) c += gen() % 3;
            int cap = trial % 2 ? overlap::pairs(n) : gen() % 5;
            overlap::Counts expected(cap + 1);
            do {
                auto permuted = b;
                for (int k = 0; k < n; ++k) permuted[k] = b[items[k]];
                auto v = overlap::shared(a, permuted);
                if (v <= cap) ++expected[v];
            } while (std::next_permutation(items.begin(), items.end()));
            assert(expected == overlap::Distribution(a, cap).histogram(b));
            assert(expected == overlap::Distribution(b, cap).histogram(a));
        }
    }
    for (int n = 2; n <= 11; ++n)
        for (int pairs = 1; pairs <= n / 2; ++pairs)
            for (int selected = 0; selected <= n; ++selected) {
                overlap::Counts expected(pairs + 1);
                for (unsigned mask = 0; mask < (1U << n); ++mask) {
                    if (std::popcount(mask) != selected) continue;
                    int intact = 0;
                    for (int i = 0; i < pairs; ++i) intact += ((mask >> (2 * i)) & 3U) == 3U;
                    ++expected[intact];
                }
                assert(expected == overlap::covered(n, pairs, selected));
                assert(expected == overlap::stratified({n}, {selected}, overlap::Sizes(pairs * 2, 0)));
            }
    for (int left = 0; left <= 5; ++left)
        for (int right = 0; right <= 4; ++right) {
            overlap::Counts expected(5);
            for (unsigned m = 0; m < 512; ++m) {
                if (std::popcount(m & 31U) != left || std::popcount(m >> 5) != right) continue;
                ++expected[((m & 3) == 3) + ((m & 12) == 12) + ((m & 48) == 48) + ((m & 192) == 192)];
            }
            assert(expected == overlap::stratified({5, 4}, {left, right}, {0, 0, 0, 0, 0, 1, 1, 1}));
        }
}
