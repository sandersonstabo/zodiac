#pragma once

#include "assessment.hpp"

namespace shortwords {
enum class Change : unsigned { shared, joint, placement };

struct Alternative {
    Domain domain;
    Change change;
    bool incoming;

    bool includes(unsigned i) const { return i==unsigned(change)*2+unsigned(incoming); }
};

inline Domain reflected(Domain d) {
    std::swap(d[1],d[2]);
    return d;
}

inline std::vector<Domain> subtract(std::vector<Domain> current, std::vector<Domain> const& excluded) {
    std::vector<Domain> next;
    for (auto const& d : excluded) {
        if (current.empty()) break;
        next.clear();
        for (auto const& row : current) outside(row,d,next);
        next.swap(current);
    }
    return current;
}

inline std::vector<Alternative> contrast(std::vector<Selection> const& rows) {
    std::vector<Domain> common, units, exchanged, paired;
    for (auto const& item : rows) {
        if (item.includes(0)) {
            common.push_back(item.domain);
            exchanged.push_back(reflected(item.domain));
        }
        if (item.includes(1)) {
            units.push_back(item.domain);
            paired.push_back(reflected(item.domain));
        }
    }
    std::vector<Alternative> out;
    auto append = [&](std::vector<Domain> difference, Change reason) {
        combine(difference);
        for (auto const& d : difference) {
            out.push_back({d,reason,false});
            out.push_back({reflected(d),reason,true});
        }
    };
    append(subtract(std::move(common),exchanged),Change::shared);
    auto joint = subtract(units,exchanged);
    append(subtract(subtract(std::move(units),paired),joint),Change::placement);
    append(std::move(joint),Change::joint);
    return out;
}
}
