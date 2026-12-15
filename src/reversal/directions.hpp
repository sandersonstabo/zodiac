#pragma once
#include "../units/inventory.hpp"
#include <map>

namespace reversal {
using units::Quantity;
using Distinct = std::array<Quantity,256>;
using Counts = std::map<std::string,Distinct>;
using Options = std::array<units::Support,4>;

inline unsigned flags(Options const& options) {
    unsigned mask = 0;
    for (unsigned i = 0; i < options.size(); ++i)
        for (unsigned o = 0; o < 2; ++o)
            if (options[i].orders[o].count()) mask |= 1u << (2*i+o);
    return mask;
}

inline std::string backwards(std::string word) {
    std::ranges::reverse(word);
    return word;
}

class Directions {
    unsigned repeated = 0;
    std::vector<units::Tables> versions;
    std::vector<std::array<Options,units::labels+1>> lookup;

    void visit(std::vector<unsigned> const& parts, unsigned at, Options const& current,
               unsigned available, unsigned other, Quantity weight, unsigned used, Counts& counts) const {
        if (at == parts.size()) {
            counts[subset(versions[0].layout.old,used)][flags(current)] += weight;
            return;
        }
        if (!(parts[at] & repeated) && std::ranges::all_of(current,&units::Support::empty)) {
            counts[subset(versions[0].layout.old,used)][0] += weight * units::falling(std::popcount(available)+other,parts.size()-at);
            return;
        }
        auto step = [&](unsigned j, unsigned remaining, unsigned outside, Quantity multiplicity) {
            Options next;
            auto const& row = lookup[parts[at]][j];
            for (unsigned i = 0; i < 4; ++i) next[i] = current[i] & row[i];
            unsigned add = j == units::residual ? 0 : repeated & parts[at];
            visit(parts,at+1,next,remaining,outside,multiplicity,used | add,counts);
        };
        for (unsigned choices = available; choices; choices &= choices-1) {
            auto j = std::countr_zero(choices);
            step(j,available^(1u<<j),other,weight);
        }
        if (other) step(units::residual,available,other-1,weight*other);
    }

public:
    Directions(std::string const& x, std::string const& y, std::string const& a, std::string const& b) {
        for (int i = 0; i < 4; ++i)
            versions.emplace_back(units::Layout(x,y,(i&1) ? backwards(a) : a,(i&2) ? backwards(b) : b));
        auto const& first = versions.front();
        auto const& old = first.layout.old;
        for (unsigned j = 0; j < old.size(); ++j)
            if (std::ranges::count(x,old[j]) > 1) repeated |= 1u << j;
        lookup.resize(first.groups.size());
        for (unsigned g = 1; g < lookup.size(); ++g)
            for (unsigned j = 0; j <= first.layout.alphabet.size(); ++j) {
                bool residual = j == first.layout.alphabet.size();
                for (unsigned i = 0; i < 4; ++i) {
                    unsigned letter = residual ? units::residual : versions[i].category(first.layout.alphabet[j]);
                    lookup[g][residual ? units::residual : j][i] = versions[i].groups[g][letter];
                }
            }
    }

    Counts count(unsigned letters = 26) const {
        auto const& layout = versions.front().layout;
        unsigned named = layout.alphabet.size();
        if (letters < named || letters > 26) throw std::invalid_argument("Insufficient alphabet");
        Counts counts;
        Options start;
        for (unsigned i = 0; i < 4; ++i) start[i] = versions[i].rotation;
        Partitions(layout.old,layout.x,layout.y).each([&](auto blocks) {
            std::ranges::stable_partition(blocks,[&](unsigned g) { return (g & repeated) != 0; });
            visit(blocks,0,start,(1u<<named)-1,letters-named,1,0,counts);
        });
        return counts;
    }
};
}
