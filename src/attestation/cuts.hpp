#pragma once

#include "readings.hpp"
#include <algorithm>
#include <map>

namespace attestation {
enum class Edit { Exact, Change, Swap, Missing, Extra };
inline constexpr std::array names{"exact","change","swap","missing","extra"};

struct Match {
    Edit operation;
    size_t position;
    constexpr auto operator<=>(Match const&) const = default;
};

using Hits = std::map<std::string,Match>;

inline bool predicted(std::string_view x) {
    return rules[2].accept(x) || rules[6].accept(x);
}

inline bool aligned(std::string_view x) {
    return x[0]=='O' && x[11]=='O' && (x[7]=='R' || x[7]=='N') && x[7]==x[12]
        && x[2]==x[10] && x[4]==x[6] && x[4]==x[8];
}

inline Hits near(std::string_view source) {
    Hits hits;
    std::array<char,13> data;
    std::string_view x{data.data(),data.size()};
    auto test = [&](Edit e, size_t i) {
        if (predicted(x)) hits.try_emplace(std::string(x),Match{e,i+1});
    };
    auto fill = [&](Edit e, size_t i, char skip) {
        Mask options = alphabet;
        auto force = [&](size_t at, char c) {
            if (i == at) options &= letter(c);
            else if (x[at] != c) options = 0;
        };
        force(0,'O');
        force(11,'O');
        if (!options) return;
        auto tie = [&](size_t a, size_t b) {
            if (i == a) options &= letter(x[b]);
            else if (i == b) options &= letter(x[a]);
            else if (x[a] != x[b]) options = 0;
        };
        tie(7,12);
        tie(2,10);
        tie(4,6);
        tie(4,8);
        if (skip) options &= ~letter(skip);
        eachLetter(options,[&](char c) {
            data[i] = c;
            test(e,i);
        });
    };
    if (source.size() == 13) {
        if (source[0] != 'O' && source[11] != 'O') return hits;
        std::copy_n(source.data(),13,data.data());
        if (predicted(x)) hits.emplace(x,Match{Edit::Exact,0});
        for (size_t i = 0; i < 13; ++i) {
            fill(Edit::Change,i,source[i]);
            data[i] = source[i];
        }
        for (size_t i = 0; i < 12; ++i) {
            if (data[i] == data[i+1]) continue;
            std::swap(data[i],data[i+1]);
            if (aligned(x)) test(Edit::Swap,i);
            std::swap(data[i],data[i+1]);
        }
    } else if (source.size() == 12) {
        if (source[0] != 'O' && source[10] != 'O') return hits;
        for (size_t i = 0; i <= 12; ++i) {
            if (i && source[0] != 'O') break;
            if (i < 11 && source[10] != 'O') continue;
            std::copy_n(source.data(),i,data.data());
            std::copy_n(source.data()+i,12-i,data.data()+i+1);
            fill(Edit::Extra,i,0);
        }
    } else if (source.size() == 14) {
        if ((source[0] != 'O' && source[1] != 'O') || (source[11] != 'O' && source[12] != 'O')) return hits;
        for (size_t i = 0; i <= 13; ++i) {
            std::copy_n(source.data(),i,data.data());
            std::copy_n(source.data()+i+1,13-i,data.data()+i);
            if (aligned(x)) test(Edit::Missing,i);
        }
    } else throw std::invalid_argument("Expected 12, 13 or 14 letters");
    return hits;
}
}
