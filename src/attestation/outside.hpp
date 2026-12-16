#pragma once

#include "../runs/sources.hpp"
#include "readings.hpp"

namespace attestation {
struct Outside {
    std::string x;
    bool expanded;
    bool extend;
};

inline constexpr std::string_view phrase = "ONEINCHANDARADIAN";

inline bool rotates(std::string_view y, runs::Alphabet const& sizes) {
    for (auto [i,j] : std::array<std::pair<int,int>,3>{{{0,25},{1,31},{5,13}}}) {
        auto n = std::count(y.begin()+i,y.begin()+j,y[i]);
        if (y[i] != y[j] || n != sizes[runs::symbol(y[i])]) return false;
    }
    return true;
}

template<class F> void extensions(Outside const& c, std::array<runs::Alphabet,3> sizes, F visit) {
    if (!Limits{Phrase::Single,c.expanded,c.extend}.accept(c.x))
        throw std::invalid_argument("Not an exact conjunction");
    auto& a = sizes[1];
    auto& b = sizes[2];
    runs::Alphabet free{};
    for (size_t j = 0; j < a.size(); ++j) {
        if (c.expanded) {
            if (!a[j]) ++a[j];
            if (!b[j]) ++b[j];
        }
        free[j] = std::min(a[j],b[j]);
    }
    std::string y(32,'.');
    y.replace(8,phrase.size(),phrase);
    y.replace(25,5+c.extend,c.x.substr(0,5+c.extend));
    y[0] = c.x[0];
    y[5] = y[13];
    y[7] = c.x[9];
    std::vector<size_t> unknown;
    auto use = [&](char d) {
        auto& n = free[runs::symbol(d)];
        if (!n) throw std::invalid_argument("Not enough signs");
        --n;
    };
    for (size_t i : {2,4,5}) use(c.x[i]);
    for (size_t i = 0; i < y.size(); ++i) {
        if (i == 13 || i == 25 || i == 31) continue;
        if (y[i] == '.') unknown.push_back(i);
        else use(y[i]);
    }
    auto walk = [&](auto&& self, size_t step) -> void {
        if (step == unknown.size()) {
            if (rotates(y,a) && rotates(y,b)) visit(y);
            return;
        }
        size_t i = unknown[step];
        for (size_t j = 0; j < free.size(); ++j) {
            if (!free[j] || (i == 1 && a[j] != b[j])) continue;
            --free[j];
            y[i] = char('A'+j);
            if (i == 1) y[31] = y[i];
            self(self,step+1);
            ++free[j];
        }
    };
    walk(walk,0);
}
}
