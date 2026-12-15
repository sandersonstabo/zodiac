#include "../src/history.hpp"

#include <cassert>
#include <random>

int main() {
    auto x = read_pattern("z13").symbols, y = read_pattern("z32").symbols;
    auto order = reading_order("z340");
    auto first = routes::diagonal(9, 17, 17, 0);
    assert(std::equal(first.begin(), first.end(), order.begin()));
    std::set<std::pair<std::string, std::string>> transforms;
    for (auto const& method : routes::family()) {
        auto a = in_order(x, method.short_side), b = in_order(y, method.long_side);
        assert(in_order(a, routes::inverse(method.short_side)) == x);
        assert(in_order(b, routes::inverse(method.long_side)) == y);
        assert(transforms.emplace(a, b).second);
    }
    history::Strings small, large;
    std::mt19937_64 random(821);
    for (int i = 0; i < 24; ++i) {
        std::array<char, 128> key{};
        for (auto& c : key) c = 'A' + random() % 6;
        auto decode = [&](std::string symbols) {
            for (auto& c : symbols) c = key[c];
            return symbols;
        };
        small.insert(decode(x));
        large.insert(decode(y));
    }
    history::Index index(x, small, false);
    auto controls = history::placements(y);
    for (size_t i = 0; i < controls.size(); i += 37) {
        auto const& labels = controls[i];
        auto fast = index.assess(y, large, labels);
        history::Counts slow{};
        for (auto const& message : large) {
            int hit = 0;
            for (auto const& word : small) {
                int misses = 0;
                for (size_t j = 0; j < 5; ++j) {
                    if (message[y.find(labels[j])] != word[x.find(coupling::shared[j])]) ++misses;
                    if (j == 3 && !misses) ++slow[2];
                }
                slow[0] += !misses;
                slow[1] += misses <= 1;
                hit |= misses <= 1;
            }
            slow[3] += hit;
        }
        assert(fast == slow);
    }
    auto direct = history::joint(x, y, small, large);
    auto match = index.assess(y, large, coupling::shared);
    assert(match[0] == direct[0] && match[1] == direct[0] + direct[1]);
}
