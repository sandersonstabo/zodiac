#pragma once

#include "thresholds.hpp"

namespace shortwords::anchors {
using Count = int64_t;
using Curve = std::array<Count,14>;
constexpr unsigned any = 26;

struct Indicators {
    unsigned bits;
    int sign;

    explicit Indicators(uint32_t mask) {
        bool invert = std::popcount(mask)>13;
        bits = invert ? (mask ^ alphabet) | (1u<<any) : mask;
        sign = invert ? -1 : 1;
    }

    int factor(unsigned i) const { return i==any ? 1 : sign; }
};

struct Square {
    std::array<std::array<Count,27>,27> data{};

    void add(Indicators row, Indicators col, Count weight) {
        for (auto x = row.bits; x; x &= x-1) {
            auto i = std::countr_zero(x);
            auto value = weight*row.factor(i);
            for (auto y = col.bits; y; y &= y-1) {
                auto j = std::countr_zero(y);
                data[i][j] += value*col.factor(j);
            }
        }
    }

    Count get(unsigned e, unsigned hook) const {
        return data[e][hook]+data[e][any]+data[any][hook]+data[any][any];
    }
};

struct Distribution {
    Count total = 0;
    std::array<Count,26> rows{}, cols{};
    Square entries;

    explicit Distribution(Square const& square) : entries(square) {
        for (unsigned i = 0; i<26; ++i) for (unsigned j = 0; j<26; ++j) {
            Count v = entries.get(i,j);
            if (v < 0) throw std::logic_error("Negative cell in spelling distribution");
            rows[i] += v;
            cols[j] += v;
            total += v;
        }
    }

    std::array<Count,3> differences(unsigned e, unsigned hook) const {
        Count both = entries.get(e,hook);
        Count either = rows[e]+cols[hook];
        return {both,either-2*both,total-either+both};
    }
};

struct Ledger {
    Curve anchors{}, repeatedCells{};
    std::array<Square,12> open;

    void add(Values const& v, Domain const& d) {
        unsigned a = v[0]!=0, n = v[1]!='M'-'A', c = v[2]!='O'-'A', m = v[3]!='N'-'A';
        unsigned six = a+n+c+m, eleven = 2*(a+n+m)+3*c;
        unsigned z = (d[1]>>('N'-'A'))&1u, k = (d[2]>>('T'-'A'))&1u;
        unsigned otherZ = std::popcount(d[1])-z, otherK = std::popcount(d[2])-k;
        std::array<unsigned,3> ways{z*k,z*otherK+k*otherZ,otherZ*otherK};
        Indicators es(d[0]), hooks(d[3]);
        for (unsigned j = 0; j<3; ++j) if (ways[j]) {
            Count count = ways[j]*std::popcount(d[0])*std::popcount(d[3]);
            anchors[six+j] += count;
            repeatedCells[eleven+j] += count;
            open[eleven+j].add(es,hooks,ways[j]);
        }
    }

    void combine(Ledger const& extra) {
        for (unsigned d = 0; d<12; ++d) {
            anchors[d] += extra.anchors[d];
            repeatedCells[d] += extra.repeatedCells[d];
            for (unsigned e = 0; e<27; ++e) for (unsigned h = 0; h<27; ++h)
                open[d].data[e][h] += extra.open[d].data[e][h];
        }
    }

    std::array<Curve,676> spellings() const {
        std::array<Curve,676> out{};
        for (unsigned d = 0; d<12; ++d) {
            Distribution dist(open[d]);
            if (dist.total!=repeatedCells[d]) throw std::logic_error("Incorrect open-cell marginal");
            for (unsigned i = 0; i<26; ++i) for (unsigned j = 0; j<26; ++j) {
                auto delta = dist.differences(i,j);
                for (unsigned k = 0; k<3; ++k) out[i*26+j][d+k] += delta[k];
            }
        }
        return out;
    }
};

using Profile = std::array<Ledger,9>;
}
