#pragma once

#include <algorithm>
#include <array>
#include <cstdint>
#include <stdexcept>
#include <string_view>

namespace quotation {
struct Pattern {
    std::array<uint64_t, 26> mask{};
    uint64_t last;
    int length;

    explicit Pattern(std::string_view input) {
        if (input.empty() || input.size() > 64) throw std::invalid_argument("Need 1 through 64 letters");
        length = static_cast<int>(input.size());
        last = uint64_t{1} << (length - 1);
        for (int i = 0; i < length; ++i) mask.at(input[i] - 'A') |= uint64_t{1} << i;
    }

    int nearest(std::string_view source) const {
        uint64_t plus = ~uint64_t{0}, minus = 0;
        int score = length, best = length;
        for (char c : source) {
            uint64_t equal = mask.at(c - 'A');
            uint64_t vertical = equal | minus;
            uint64_t horizontal = (((equal & plus) + plus) ^ plus) | equal;
            uint64_t gain = minus | ~(horizontal | plus);
            uint64_t loss = plus & horizontal;
            score += ((last & gain) != 0) - ((last & loss) != 0);
            best = std::min(best, score);
            if (!best) break;
            plus = (loss << 1) | ~(vertical | (gain << 1));
            minus = (gain << 1) & vertical;
        }
        return best;
    }
};
}
