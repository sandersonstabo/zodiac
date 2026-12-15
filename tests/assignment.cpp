#include "../src/assignment.hpp"

#include <cassert>
#include <random>

int main() {
    std::mt19937 rng(3733251);
    for (int m = 1; m <= 8; ++m) {
        std::vector<int> letters(m);
        std::iota(letters.begin(), letters.end(), 0);
        for (int trial = 0; trial < 30; ++trial) {
            int n = rng() % (m + 1);
            assignment::Matrix weights{};
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < m; ++j) weights[i][j] = rng() % 9;
            int best = 0;
            do {
                int sum = 0;
                for (int i = 0; i < n; ++i) sum += weights[i][letters[i]];
                best = std::max(best, sum);
            } while (std::next_permutation(letters.begin(), letters.end()));
            assert(best == assignment::maximum(weights, n, m));
        }
    }
    std::string pattern = "AaABBCba";
    assignment::Matcher match(pattern);
    for (int trial = 0; trial < 180; ++trial) {
        int n = 7 + rng() % 3;
        std::string guess(n, '.');
        for (auto& c : guess) c = "ABC."[rng() % 4];
        assignment::Cost best{10, 10};
        for (int k = 0; k < 243; ++k) {
            int r = k;
            std::string key;
            for (int i = 0; i < 5; ++i) {
                key += 'A' + r % 3;
                r /= 3;
            }
            std::string text;
            for (auto c : pattern) text += key[uppercase(c) ? c - 'A' : c - 'a' + 3];
            for (int s = 0; s < std::max(8, n); ++s) {
                auto x = guess, y = text;
                if (n < 8) y.erase(s, 1);
                if (n > 8) x.erase(s, 1);
                int v = n != 8;
                for (size_t i = 0; i < x.size(); ++i) v += x[i] != '.' && x[i] != y[i];
                best.merged = std::min(best.merged, v);
                if (key[0] != key[1] && key[1] != key[2] && key[0] != key[2])
                    best.distinct = std::min(best.distinct, v);
            }
        }
        assert(best == match.read(guess));
    }
}
