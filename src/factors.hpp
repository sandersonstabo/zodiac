#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace factors {
inline constexpr int variables = 4;
inline constexpr int subsets = 1 << variables;
inline constexpr int impossible = std::numeric_limits<int>::min() / 4;
inline constexpr std::array<int, 6> power{1, 26, 676, 17576, 456976, 11881376};
using Profile = std::array<int, 26>;

inline int entries(int mask) {
    return power[std::popcount(static_cast<unsigned>(mask))];
}

inline int project(int index, int from, int to) {
    int result = 0, factor = 1;
    while (from) {
        int bit = from & -from;
        if (to & bit) {
            result += factor * (index % 26);
            factor *= 26;
        }
        index /= 26;
        from ^= bit;
    }
    return result;
}

struct Term {
    int fixed = 0;
    int mask = 0;
    std::array<int, variables> step{};

    explicit Term(std::string_view gram) {
        if (gram.empty() || gram.size() > 5) throw std::invalid_argument("Invalid context width");
        int index = 0;
        for (auto it = gram.rbegin(); it != gram.rend(); ++it, ++index) {
            if (*it >= 'A' && *it <= 'Z') fixed += (*it - 'A') * power[index];
            else {
                int variable = *it - '0';
                if (variable < 0 || variable >= variables) throw std::invalid_argument("Invalid variable");
                mask |= 1 << variable;
                step[variable] += power[index];
            }
        }
    }
};

class Solver {
    std::array<std::vector<int>, subsets> values;
    std::array<bool, subsets> active{};

    int* factor(int mask) {
        if (!active[mask]) {
            active[mask] = true;
            values[mask].assign(entries(mask), 0);
        }
        return values[mask].data();
    }

    int neighbors(int bit) const {
        int joined = 0;
        for (int i = 1; i < subsets; ++i)
            if (active[i] && (i & bit)) joined |= i;
        return joined;
    }

    static int* add(int* row, Term const& term, int mask, int const* table) {
        if (!mask) {
            *row += *table;
            return row + 1;
        }
        int first = std::bit_floor(static_cast<unsigned>(mask));
        auto jump = term.step[std::countr_zero(static_cast<unsigned>(first))];
        mask ^= first;
        if (!mask) {
            for (int i = 0; i < 26; ++i) row[i] += table[jump * i];
            return row + 26;
        }
        for (int i = 0; i < 26; ++i) row = add(row, term, mask, table + jump * i);
        return row;
    }

    void eliminate(int bit, int remaining) {
        std::array<int, subsets / 2> inputs, strides;
        int count = 0;
        for (int i = 1; i < subsets; ++i) {
            if (!active[i] || !(i & bit)) continue;
            inputs[count] = i;
            strides[count++] = entries(i & (bit - 1));
            active[i] = false;
        }
        int* result = factor(remaining);
        int n = entries(remaining);
        for (int i = 0; i < n; ++i) {
            alignas(64) Profile row{};
            for (int j = 0; j < count; ++j) {
                int mask = inputs[j], stride = strides[j];
                int offset = project(i, remaining, mask);
                offset += offset / stride * (25 * stride);
                auto values_at = values[mask].data() + offset;
                if (stride == 1) {
                    for (int k = 0; k < 26; ++k) row[k] += values_at[k];
                } else {
                    for (int k = 0; k < 26; ++k) row[k] += values_at[k * stride];
                }
            }
            result[i] += *std::max_element(row.begin(), row.end());
        }
    }

public:
    template<class Table>
    Profile solve(std::string_view masked, Table const& lookup) {
        active.fill(false);
        int bits = 0;
        for (size_t i = 0; i < masked.size(); ++i) {
            size_t n = std::min(i + 1, size_t{5});
            Term term(masked.substr(i + 1 - n, n));
            bits |= term.mask;
            add(factor(term.mask), term, term.mask, lookup.data(n) + term.fixed);
        }
        while (bits & ~1) {
            int narrow = variables + 1, selected = 0, merge = 0;
            for (int bit = 2; bit < subsets; bit <<= 1) {
                if (!(bits & bit)) continue;
                int union_mask = neighbors(bit);
                int width = std::popcount(static_cast<unsigned>(union_mask));
                if (width < narrow) {
                    narrow = width;
                    selected = bit;
                    merge = union_mask;
                }
            }
            eliminate(selected, merge ^ selected);
            bits ^= selected;
        }
        int fixed = active[0] ? values[0][0] : 0;
        Profile result;
        for (int i = 0; i < 26; ++i) result[i] = fixed + (active[1] ? values[1][i] : 0);
        return result;
    }
};
}
