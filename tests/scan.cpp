#include "../src/scan.hpp"
#include <cassert>
#include <random>
#include <tuple>

using Match = std::tuple<size_t, bool, std::string>;

int main() {
    std::mt19937 random(1970);
    std::string alphabet = "AbCba !\t-\303\2530";
    for (size_t n = 0; n < 400; ++n) {
        std::string text, expected;
        std::vector<size_t> positions;
        for (size_t i = 0; i < n; ++i) {
            char c = alphabet[random() % alphabet.size()];
            text += c;
            if (c >= 'a' && c <= 'z') c -= 32;
            if (c >= 'A' && c <= 'Z') {
                expected += c;
                positions.push_back(i);
            }
        }
        Book book(text);
        assert(book.letters == expected);
        for (auto raw : {"a", "ab", "aab", "abb\na", "acbcbac", "abcdefegehcag"}) {
            Pattern pattern(raw);
            std::vector<Match> observed, reference;
            book.scan(pattern, [&](auto i, auto whole, auto window) { observed.emplace_back(i, whole, window); });
            size_t width = pattern.symbols.size();
            for (size_t i = 0; i + width <= expected.size(); ++i) {
                bool matches = true;
                for (size_t j = 0; j < width; ++j)
                    for (size_t k = 0; k < j; ++k)
                        if (pattern.symbols[j] == pattern.symbols[k] && expected[i+j] != expected[i+k]) matches = false;
                bool left = i == 0 || positions[i] > positions[i-1] + 1;
                bool right = i + width == positions.size() || positions[i+width] > positions[i+width-1] + 1;
                if (matches) reference.emplace_back(i, left && right, expected.substr(i, width));
            }
            assert(reference == observed);
        }
    }
}
