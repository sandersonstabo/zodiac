#pragma once

#include "../rotation.hpp"
#include "readings.hpp"
#include <sstream>

namespace attestation::combined {
using Code = std::uint64_t;
inline constexpr std::string_view signs = "AENz0KM[";
inline constexpr std::array<unsigned,13> order{0,1,2,3,4,5,4,6,4,7,2,0,6};

inline std::string decode(Code n) {
    std::string w;
    for (auto i : order) w += char('A'+((n>>(5*i))&31));
    return w;
}

struct Case {
    std::array<std::array<bool,16>,26> allow{};
    std::array<unsigned,4> offsets{};
    std::array<char,4> links{};
    unsigned free = 0;
    Code pinned = 0;

    Case(std::string const& x, Pattern const& z, std::string const& y) {
        if (x != "AENz0K0M0[NAM" || !z.matches(y) || !std::ranges::all_of(y,uppercase))
            throw std::invalid_argument("Invalid case");
        for (size_t i = 0; i < signs.size(); ++i) {
            auto j = z.symbols.find(signs[i]);
            if (j == std::string::npos) offsets.at(free++) = i;
            else pinned |= Code(y[j]-'A') << (5*i);
        }
        for (size_t i = 0; i < links.size(); ++i) {
            auto j = z.symbols.find("CLPW"[i]);
            links[i] = j == std::string::npos ? 0 : y[j];
        }
        for (int j = 0; j < 26; ++j) {
            std::string fixed;
            for (char c : z.distinct) if (y[z.symbols.find(c)] == 'A'+j) fixed += c;
            for (unsigned mask = 0; mask < (1u<<free); ++mask) {
                auto group = fixed;
                for (unsigned i = 0; i < free; ++i) if (mask & (1u<<i)) group += signs[offsets[i]];
                allow[j][mask] = rotations_fit(group,x,z.symbols);
            }
            if (!allow[j][0]) throw std::invalid_argument("Impossible case");
        }
    }

    unsigned matches(Code code) const {
        unsigned mask = 0;
        constexpr std::array<unsigned,4> index{0,2,4,5};
        for (int i = 0; i < 4; ++i) {
            auto j = index[i];
            if ('A'+int((code>>(5*j))&31) == links[i]) mask |= 1u << i;
        }
        return mask;
    }

    template<class F>
    void walk(F add, unsigned width = 26) const {
        std::array<unsigned,26> occupancy{};
        auto advance = [&](auto&& self, unsigned i, Code word) -> void {
            if (i == free) {
                add(word);
                return;
            }
            auto bit = 1u<<i;
            for (unsigned j = 0; j < width; ++j) {
                auto next = occupancy.at(j) | bit;
                if (!allow[j][next]) continue;
                occupancy[j] = next;
                self(self,i+1,word | (Code(j)<<(5*offsets[i])));
                occupancy[j] ^= bit;
            }
        };
        advance(advance,0,pinned);
    }
};
}
