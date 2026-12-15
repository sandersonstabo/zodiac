#include "../src/clues.hpp"

#include <cassert>
#include <random>

namespace {
std::vector<std::string> align(std::string const& word, size_t n) {
    std::vector<std::string> result;
    if (word.size() == n) result.push_back(word);
    if (word.size() + 1 == n)
        for (size_t i = 0; i < n; ++i) result.push_back(word.substr(0, i) + '.' + word.substr(i));
    if (word.size() == n + 1)
        for (size_t i = 0; i <= n; ++i) result.push_back(history::omit(word, i));
    return result;
}

int reference(std::string const& signs, std::string const& a, std::string const& b) {
    Repeats all(signs);
    int best = 3;
    for (auto const& x : align(a, 13)) {
        for (auto const& y : align(b, 32)) {
            auto combined = x + y;
            std::replace(combined.begin(), combined.end(), '.', char(0));
            int gap = (a.size() != 13) + (b.size() != 32);
            best = std::min(best, gap + all.changes(combined));
        }
    }
    return best;
}
}

int main() {
    auto x = read_pattern("z13").symbols, y = read_pattern("z32").symbols;
    std::mt19937 gen(150045);
    for (int i = 0; i < 90; ++i) {
        std::array<char, 128> key{};
        for (char& c : key) c = 'A' + gen() % 26;
        auto make = [&](std::string const& cipher) {
            history::Strings texts;
            for (int j = 0; j < 5; ++j) {
                auto value = cipher;
                for (char& c : value) c = gen() % 5 ? key.at(c) : '.';
                for (int k = 0; k < j; ++k) value[gen() % value.size()] = 'A' + gen() % 26;
                if (j == 1) value.erase(gen() % value.size(), 1);
                if (j == 2) value.insert(gen() % value.size(), 1, 'L');
                texts.insert(value);
            }
            return texts;
        };
        auto a = make(x), b = make(y);
        auto got = clues::Pairing(clues::Pool(x, a), clues::Pool(y, b));
        history::Counts counts{}, best_left{}, best_right{};
        for (auto const& lhs : a) {
            int best = 3;
            for (auto const& rhs : b) {
                int cost = reference(x + y, lhs, rhs);
                ++counts[cost];
                best = std::min(best, cost);
            }
            ++best_left[best];
        }
        for (auto const& rhs : b) {
            int best = 3;
            for (auto const& lhs : a) best = std::min(best, reference(x + y, lhs, rhs));
            ++best_right[best];
        }
        assert(counts == got.pairs && best_left == got.left && best_right == got.right);
    }
    auto masks = clues::anchors("ABC", "DEF", true);
    for (auto const& mask : masks) {
        assert(mask.size() == 32 && mask.ends_with("DEF"));
        assert(mask.find("ABC") + 3 <= mask.find("DEF"));
    }
    for (size_t i = 0; i + 6 <= 32; ++i)
        assert(masks.contains(std::string(i, '.') + "ABC" + std::string(26 - i, '.') + "DEF"));
}
