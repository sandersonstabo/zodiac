#include "../src/placements.hpp"

#include <cassert>
#include <random>

int main() {
    auto x = read_pattern("z13").symbols, y = read_pattern("z32").symbols;
    std::mt19937_64 rng(2907411);
    auto choices = history::placements(y);
    for (int round = 0; round < 120; ++round) {
        auto labels = choices[rng() % choices.size()];
        if (round == 0) labels = coupling::shared;
        auto altered = y;
        for (char& sign : altered) {
            auto pos = labels.find(sign);
            if (pos != std::string::npos) sign = coupling::shared[pos];
            else if (auto old = coupling::shared.find(sign); old != std::string_view::npos) sign = 'a' + old;
        }
        std::array<char, 128> key{};
        for (char& c : key) c = 'A' + rng() % 5;
        auto pool = [&](std::string const& cipher) {
            history::Strings words;
            auto plain = cipher;
            for (char& c : plain) c = key.at(c);
            words.insert(plain);
            for (size_t i = 0; i < 7; ++i) {
                auto pos = rng() % plain.size();
                words.insert(history::omit(plain, pos));
                words.insert(plain.substr(0, pos) + 'D' + plain.substr(pos));
                auto changed = plain;
                changed[pos] = 'B';
                words.insert(changed);
            }
            return words;
        };
        auto small = pool(x), large = pool(altered);
        placements::Index index(x, small);
        auto columns = placements::candidates(y, large);
        auto direct = placements::score({y, labels}, index, columns);
        auto full = history::joint(x, altered, small, large);
        assert(direct.perfect == full[0] && direct.near == full[0] + full[1]);
        auto stripped = placements::strip(large, altered.size(), altered.find('z'));
        clues::Pairing exact(clues::Pool(x, small), clues::Pool(altered, stripped));
        assert(direct.crosshair == exact.pairs[0]);
    }
}
