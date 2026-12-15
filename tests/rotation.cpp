#include "../src/keys.hpp"
#include <cassert>
#include <random>

bool fits_order(std::string_view order, std::string_view text) {
    std::string projected;
    for (auto c : text)
        if (order.find(c) != std::string_view::npos) projected += c;
    if (projected.empty()) return true;
    auto start = order.find(projected[0]);
    for (size_t i = 0; i < projected.size(); ++i)
        if (order[(start + i) % order.size()] != projected[i]) return false;
    return true;
}

bool brute_group(std::string group, std::string const& x, std::string const& y) {
    std::ranges::sort(group);
    do {
        if (fits_order(group, x) && fits_order(group, y)) return true;
    } while (std::next_permutation(group.begin() + 1, group.end()));
    return false;
}

void verify(std::string const& x, std::string const& y) {
    Constraints test(x, y);
    int groups = 1 << test.alphabet.size();
    std::vector<bool> possible(groups, true);
    for (int mask = 1; mask < groups; ++mask) {
        auto signs = subset(test.alphabet, mask);
        possible[mask] = brute_group(signs, x, y);
        assert(possible[mask] == rotations_fit(signs, x, y));
        assert(possible[mask] == test.allows(signs));
    }
    for (int colors = 1; colors <= 4; ++colors) {
        int assignments = 1, valid = 0;
        for (size_t i = 0; i < test.alphabet.size(); ++i) assignments *= colors;
        for (int i = 0; i < assignments; ++i) {
            std::array<int, 4> blocks{};
            int code = i;
            for (size_t s = 0; s < test.alphabet.size(); ++s) {
                blocks[code % colors] |= 1 << s;
                code /= colors;
            }
            valid += std::ranges::all_of(blocks, [&](int block) { return possible[block]; });
        }
        assert(count_keys(x, y, colors).keys == valid);
    }
}

int main() {
    verify("ABCA", "CAB");
    verify("ABCA", "CBA");
    verify("AB", "ACDEFB");
    verify("ABAC", "CAEFGD");
    verify("A", "BCDEFG");
    std::mt19937 generator(130032);
    for (int trial = 0; trial < 300; ++trial) {
        std::string x, y;
        for (int i = 0; i < 12; ++i) {
            auto& text = i < 4 ? x : y;
            text += static_cast<char>('A' + generator() % 7);
        }
        verify(x, y);
    }
}
