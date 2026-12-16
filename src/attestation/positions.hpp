#pragma once

#include "../rotation.hpp"
#include "readings.hpp"
#include <array>
#include <bit>
#include <limits>

namespace attestation::positions {
using Sites = std::array<int,5>;
using Set = std::uint32_t;
inline constexpr Sites actual{8,26,9,7,28};
inline constexpr std::string_view signs = "C9J|#Ok[AMf8?ORTGX6FDVj%HCELzPW9";
inline constexpr std::array<int,7> shortPath{0,1,4,2,3,0,2};

inline bool open(std::string_view y) {
    return y.find(y[5]) == 5 && y.rfind(y[5]) == 13;
}

inline bool possible(std::string_view y) {
    auto last = y.find(y[0],26);
    return open(y) && (last == std::string_view::npos || last == 31);
}

inline std::vector<int> singleton() {
    std::vector<int> slots;
    for (int i = 0; i < int(signs.size()); ++i)
        if (signs.find(signs[i]) == signs.rfind(signs[i])) slots.push_back(i);
    return slots;
}

inline constexpr std::array<std::string_view,5> groups{"all","permutations","capitals","spacings","actual"};

template<class F>
void placements(F visit) {
    auto slots = singleton();
    std::array<bool,32> fixed{};
    for (int i : actual) fixed[i] = true;
    for (int a : slots) for (int e : slots) if (a != e)
    for (int m : slots) if (m != a && m != e)
    for (int h : slots) if (h != a && h != e && h != m)
    for (int z : slots) if (z != a && z != e && z != m && z != h) {
        Sites key{a,e,m,h,z};
        visit(key, [&](auto add) {
            add(0);
            if (fixed[a] && fixed[e] && fixed[m] && fixed[h] && fixed[z]) add(1);
            if (h == actual[3] && z == actual[4] &&
                uppercase(signs[a]) && uppercase(signs[e]) && uppercase(signs[m])) {
                add(2);
                if (m == a+1 && z == e+2) add(3);
            }
            if (key == actual) add(4);
        });
    }
}

struct Choices {
    Set looser = 0;
    Set rotation = 0;
    Set simple = 0;
};

struct Tables {
    using Matrix = std::array<std::array<Set,32>,32>;
    Matrix equal{}, next{};
    std::array<std::array<Set,4>,32> sizes{};
    Set allow = 0;
    std::vector<std::string> readings;

    void add(std::string const& y) {
        if (y.size() != signs.size() || !std::ranges::all_of(y,uppercase) ||
            y[0] != y[25] || y[1] != y[31] || y[5] != y[13]) throw std::invalid_argument("Invalid spelling");
        if (std::popcount(letters(y)) > 23) throw std::invalid_argument("Fewer than three spare letters");
        if (!open(y)) return;
        if (readings.size() == std::numeric_limits<Set>::digits) throw std::overflow_error("Too many eligible rows");
        Set bit = Set(1) << readings.size();
        readings.push_back(y);
        if (possible(y)) allow |= bit;
        for (int i = 0; i < 32; ++i) {
            int first = -1, successor = -1, count = 0;
            for (int j = 0; j < 32; ++j) if (y[i] == y[j]) {
                ++count;
                equal[i][j] |= bit;
                if (first < 0) first = j;
                if (successor < 0 && j > i) successor = j;
            }
            if (count < 4) sizes[i][count] |= bit;
            next[i][successor < 0 ? first : successor] |= bit;
        }
    }

    Choices classify(Sites const& sites) const {
        auto [a,e,m,h,z] = sites;
        auto one = sizes[m][1];
        auto two = sizes[m][2] & (equal[m][a] | equal[m][h]);
        auto three = sizes[m][3] & equal[m][a] & equal[m][h];
        Choices result{one | two | three,0,0};
        auto remaining = result.looser & allow;
        if (!remaining) return result;
        Set coincidences = 0;
        for (int i = 0; i < 6; ++i) {
            int u = sites[shortPath[i]];
            Set unset = remaining;
            for (int j = i+1; j < 7; ++j) {
                int v = sites[shortPath[j]];
                Set same = equal[u][v];
                if (i < 5 && j < 5) coincidences |= same;
                remaining &= ~(unset & same & ~next[u][v]);
                unset &= ~same;
            }
        }
        result.rotation = remaining;
        result.simple = remaining & ~coincidences;
        return result;
    }
};
}
