#pragma once

#include "coupling.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <numeric>

namespace packing {
using Counts = std::array<int, 26>;

inline Counts inventory(std::string_view letters) {
    Counts result{};
    for (char c : letters) ++result.at(c - 'A');
    return result;
}

inline int match(Counts& available, int total, int pairs, int singles, bool triple) {
    if (!total) return 0;
    if (!triple && !pairs) return std::min(total, singles);
    int group = triple ? 3 : 2;
    int best = 0;
    uint64_t tried = 0;
    for (int& count : available) {
        if (!count) continue;
        auto bit = uint64_t{1} << std::min(count, 63);
        if (tried & bit) continue;
        tried |= bit;
        auto assigned = std::min(group, count);
        count -= assigned;
        auto covered = assigned + match(available, total - assigned, pairs - !triple, singles, false);
        count += assigned;
        best = std::max(best, covered);
        if (best == total) break;
    }
    return best;
}

inline int distance(std::string_view short_guess, std::string_view signature, unsigned active = 31) {
    if (signature.size() != 5 || active > 31) throw std::invalid_argument("Invalid link specification");
    constexpr std::array multiplicity{2, 1, 2, 1, 1};
    auto pool = inventory(short_guess);
    int n = static_cast<int>(short_guess.size());
    int best = std::max(13, n);
    for (unsigned changed = 0; changed < 32; ++changed) {
        if (changed & ~active) continue;
        int penalty = std::popcount(changed);
        if (penalty + std::abs(13 - n) >= best) continue;
        Counts left = pool;
        int used = 0, pairs = 1, singles = 1;
        for (int i = 0; i < 5; ++i) {
            auto width = multiplicity[i];
            if (!(((active ^ changed) >> i) & 1U)) {
                pairs += width == 2;
                singles += width == 1;
                continue;
            }
            int& count = left.at(signature[i] - 'A');
            int covered = std::min(width, count);
            count -= covered;
            used += covered;
        }
        auto matched = used + match(left, n - used, pairs, singles, true);
        best = std::min(best, penalty + std::max(n, 13) - matched);
    }
    return best;
}
}
