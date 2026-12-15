#pragma once

#include "placements.hpp"

namespace units {
using Quantity = uint64_t;

struct Census {
    std::array<std::array<Quantity,capacity+1>,capacity+1> lengths{};
    std::array<std::array<Quantity,capacity>,2> offsets{};

    void add(Support const& mask, Quantity weight) {
        lengths[mask.orders[0].count()][mask.orders[1].count()] += weight;
        for (unsigned o = 0; o < 2; ++o)
            mask.orders[o].each([&](unsigned j) { offsets[o][j] += weight; });
    }

    Quantity total() const {
        Quantity n = 0;
        for (auto const& row : lengths) for (Quantity value : row) n += value;
        return n;
    }

    bool operator==(Census const&) const = default;
};

inline Quantity falling(unsigned available, unsigned required) {
    Quantity result = 1;
    while (required--) {
        if (!available) return 0;
        result *= available--;
    }
    return result;
}

class Population {
    Tables const& tables;
    unsigned others, named;

    void assign(std::vector<unsigned> const& parts, unsigned at, Support allowed,
                unsigned remaining, unsigned outside, Quantity weight, Census& out) const {
        if (at == parts.size()) {
            out.add(allowed,weight);
            return;
        }
        if (allowed.empty()) {
            out.lengths[0][0] += weight * falling(std::popcount(remaining)+outside,parts.size()-at);
            return;
        }
        auto const& row = tables.groups[parts[at]];
        for (unsigned choices = remaining; choices; choices &= choices-1) {
            unsigned j = std::countr_zero(choices);
            assign(parts,at+1,allowed & row[j],remaining ^ (1u << j),outside,weight,out);
        }
        if (outside)
            assign(parts,at+1,allowed & row[residual],remaining,outside-1,weight*outside,out);
    }

    void label(unsigned at, Support allowed, Quantity weight, Census& out) const {
        if (at == tables.layout.old.size()) {
            out.add(allowed,weight);
            return;
        }
        if (tables.layout.y.find(tables.layout.old[at]) == std::string::npos) {
            label(at+1,allowed,weight*(others+named),out);
            return;
        }
        auto const& row = tables.singles[at];
        for (unsigned j = 0; j < named; ++j) label(at+1,allowed & row[j],weight,out);
        if (others) label(at+1,allowed & row[residual],weight*others,out);
    }

public:
    explicit Population(Tables const& index, unsigned letters = 26)
        : tables(index), others(letters-index.layout.alphabet.size()), named(index.layout.alphabet.size()) {
        if (letters > 26 || letters < named) throw std::invalid_argument("Cannot represent all anchor letters");
    }

    Census rotation() const {
        Census counts;
        auto const& layout = tables.layout;
        Partitions(layout.old,layout.x,layout.y).each([&](auto const& parts) {
            assign(parts,0,tables.rotation,(1u << named)-1,others,1,counts);
        });
        return counts;
    }

    Census direct() const {
        Census counts;
        label(0,tables.direct,1,counts);
        return counts;
    }
};
}
