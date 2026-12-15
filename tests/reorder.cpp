#include "../src/rotation.hpp"
#include <cassert>

bool permutable(std::string x, std::string y) {
    auto signs = Pattern(x + y).distinct;
    std::ranges::sort(x);
    do {
        std::ranges::sort(y);
        do {
            if (rotations_fit(signs, x, y)) return true;
        } while (std::next_permutation(y.begin(), y.end()));
    } while (std::next_permutation(x.begin(), x.end()));
    return false;
}

int main() {
    std::vector<std::string> patterns;
    for (unsigned mask = 0; mask < 256; ++mask) {
        std::string s;
        for (unsigned i = 0; i < 4; ++i)
            s.append((mask >> (2 * i)) & 3, static_cast<char>('A' + i));
        if (s.size() <= 5) patterns.push_back(s);
    }
    for (auto const& x : patterns)
        for (auto const& y : patterns) {
            if (x.empty() && y.empty()) continue;
            auto signs = Pattern(x + y).distinct;
            assert(permutable(x, y) == compatible(signs, x, y, Rule::Reordered));
        }
}
