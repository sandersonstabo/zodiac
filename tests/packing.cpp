#include "../src/packing.hpp"
#include "../src/history.hpp"

#include <cassert>
#include <random>

namespace {
int brute(std::string_view guess, std::string_view key, unsigned active) {
    auto text = read_pattern("z13");
    std::string chars = text.distinct;
    int best = 10000;
    for (int i = 0; i < 6561; ++i) {
        auto available = packing::inventory(guess);
        std::array<char, 128> values{};
        int number = i;
        for (auto c : chars) {
            values[c] = static_cast<char>('A' + number % 3);
            number /= 3;
        }
        int covered = 0;
        for (auto c : text.symbols) covered += --available[values[c] - 'A'] >= 0;
        int cost = std::max(13, static_cast<int>(guess.size())) - covered;
        for (size_t j = 0; j < 5; ++j)
            if ((active >> j) & 1U) cost += values[coupling::shared[j]] != key[j];
        best = std::min(best, cost);
    }
    return best;
}
}

int main() {
    std::mt19937_64 random(7);
    auto sample = [&](int n) {
        std::string text;
        while (n--) text += char('A' + random() % 3);
        return text;
    };
    for (int i = 0; i < 180; ++i) {
        auto key = sample(5);
        auto text = sample(8 + i % 11);
        unsigned mask = i % 2 ? 31 : random() % 32;
        assert(packing::distance(text, key, mask) == brute(text, key, mask));
    }
}
