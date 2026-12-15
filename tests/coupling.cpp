#include "../src/coupling.hpp"
#include "../src/trials.hpp"
#include <cassert>

namespace {
std::vector<std::string> alternatives(std::string guess, size_t n) {
    std::vector<std::string> words;
    if (guess.size() == n) words.push_back(guess);
    if (guess.size() == n + 1)
        for (size_t i = 0; i <= n; ++i) words.push_back(guess.substr(0, i) + guess.substr(i + 1));
    if (guess.size() + 1 == n)
        for (size_t i = 0; i < n; ++i) words.push_back(guess.substr(0, i) + char(0) + guess.substr(i));
    return words;
}

int brute(std::string const& left, std::string const& right, std::string const& x, std::string const& y, unsigned mask) {
    std::string symbols = left + right;
    for (size_t k = 0; k < coupling::shared.size(); ++k)
        if (!((mask >> k) & 1U)) symbols[13 + right.find(coupling::shared[k])] = static_cast<char>('a' + k);
    Repeats repeats(symbols);
    int total = 3;
    auto gaps = int(x.size() != left.size()) + int(y.size() != right.size());
    auto ys = alternatives(y, right.size());
    for (auto const& a : alternatives(x, left.size()))
        for (auto const& b : ys) total = std::min(total, gaps + repeats.changes(a + b));
    return total;
}
}

int main() {
    auto left = read_pattern("z13").symbols;
    auto right = read_pattern("z32").symbols;
    coupling::Layout small(left), big(right);
    std::mt19937_64 random(7114);
    for (int trial = 0; trial < 800; ++trial) {
        std::array<char, 128> key{};
        for (auto& c : key) c = 'A' + random() % 26;
        auto guess = [&](auto const& symbols) {
            std::string text;
            for (char c : symbols) text += key[c];
            switch (random() % 4) {
                case 0: text.erase(random() % text.size(), 1); break;
                case 1: text.insert(random() % (text.size() + 1), 1, 'X'); break;
                case 2: text[random() % text.size()] = 'Y'; break;
            }
            return text;
        };
        auto x = guess(left), y = guess(right);
        unsigned mask = trial % 2 ? 31 : random() % 32;
        assert(coupling::distance(small.read(x), big.read(y), mask) == brute(left, right, x, y, mask));
    }
    auto short_fit = small.read("ABCDEFEGEHCIG");
    std::string long_guess(32, 'W');
    for (char c : coupling::shared)
        long_guess[right.find(c)] = std::string("ABCDEFEGEHCIG").at(left.find(c));
    auto a = right.find('A');
    assert(coupling::distance(short_fit, big.read(long_guess)) == 1);
    long_guess[a] = 'I';
    assert(coupling::distance(short_fit, big.read(long_guess)) == 1);
    long_guess[a] = 'Z';
    assert(coupling::distance(short_fit, big.read(long_guess)) == 2);
}
