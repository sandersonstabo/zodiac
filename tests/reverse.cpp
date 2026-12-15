#include "../src/reverse.hpp"
#include <cassert>
#include <random>

unsigned brute_force(Pattern const& x, Pattern const& y, std::string const& message) {
    std::array<std::string, 26> groups;
    for (char sign : y.distinct) groups[message.at(y.symbols.find(sign)) - 'A'] += sign;
    bool fits[26][8]{};
    for (int i = 0; i < 26; ++i) {
        for (int mask = 0; mask < 8; ++mask)
            fits[i][mask] = rotations_fit(groups[i] + subset("0NK", mask), x.symbols, y.symbols);
        if (!fits[i][0]) return 0;
    }
    unsigned total = 0;
    for (int c = 0; c < 26; ++c)
        for (int n = 0; n < 26; ++n)
            for (int k = 0; k < 26; ++k)
                total += fits[c][1 + 2 * (n == c) + 4 * (k == c)] &&
                         fits[n][2 + (n == c) + 4 * (n == k)] &&
                         fits[k][4 + (c == k) + 2 * (n == k)];
    return total;
}

void compare_costs(Pattern const& x, Pattern const& y, std::string const& text) {
    Observation observed;
    observed.read(y.symbols, text);
    auto key = observed.key;
    Costs reference{};
    for (char c = 'A'; c <= 'Z'; ++c)
        for (char n = 'A'; n <= 'Z'; ++n)
            for (char k = 'A'; k <= 'Z'; ++k) {
                key['0'] = c;
                key['N'] = n;
                key['K'] = k;
                std::string a;
                for (unsigned char sign : x.symbols) a += key[sign];
                auto full = observed;
                full.read(x.symbols, a);
                ++reference[full.exceptions()];
            }
    assert(completion_costs(x, observed) == reference);
}

int main() {
    auto x = read_pattern("z13"), y = read_pattern("z32");
    std::mt19937 random(19700626);
    std::string core, rest;
    for (char c : y.distinct) {
        if (x.symbols.find(c) != std::string::npos || std::ranges::count(y.symbols, c) > 1) core += c;
        else rest += c;
    }
    std::vector<unsigned> slots;
    int trial = 0;
    Partitions(core, x.symbols, y.symbols).each([&](auto const& blocks) {
        for (int attempt = 0; attempt < 12; ++attempt) {
            std::array<char, 128> key{};
            unsigned taken = 0;
            for (auto mask : blocks) {
                for (unsigned char sign : subset(core, mask)) key[sign] = 'A' + taken;
                ++taken;
            }
            std::ranges::shuffle(rest, random);
            auto fresh = std::min(26u - taken, static_cast<unsigned>(rest.size()));
            if (attempt < 6) fresh = 1 + random() % fresh;
            else fresh -= attempt % 3;
            for (unsigned i = 0; i < rest.size(); ++i)
                key[static_cast<unsigned char>(rest[i])] = 'A' + (i < fresh ? taken + i : random() % (taken + fresh));
            std::string text;
            for (unsigned char s : y.symbols) text += key[s];
            auto result = assess(x, y, text);
            auto value = std::get_if<Options>(&result);
            auto expected = brute_force(x, y, text);
            assert((value ? value->count() : 0u) == expected);
            if (value) slots.push_back(value->unused);
            Observation fixed;
            fixed.read(y.symbols, text);
            auto counts = completion_costs(x, fixed);
            assert(counts[0] == expected);
            auto best = minimum_breaks(x, y, text);
            auto start = std::ranges::find_if(counts, [](unsigned n) { return n > 0; });
            assert(best.joint == start - counts.begin());
            if (++trial % 137 == 0) compare_costs(x, y, text);
        }
    });
    assert(std::ranges::min(slots) == 0 && std::ranges::max(slots) > 10);
    auto observed = completions(x, y);
    mpz_class weighted = 0, projected = 0;
    for (auto const& [choices, count] : observed) {
        weighted += choices.count() * count;
        projected += count;
    }
    auto shared = x.symbols;
    std::erase_if(shared, [&](char s) { return y.symbols.find(s) == std::string::npos; });
    assert(projected == count_keys(shared, y.symbols, 26).keys);
    assert(weighted == count_keys(x.symbols, y.symbols, 26).keys);
}
