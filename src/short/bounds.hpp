#pragma once

#include "solver.hpp"

namespace shortwords {
using Scores = std::array<Number,4>;
using Cutoffs = std::array<Number const*,4>;

struct Limits {
    Solver solver;
    std::array<Counts,14> cells;
    Number scratch;
    Scores scores;
    uint64_t nodes = 0, leaves = 0;

    Limits(Lexicon const& index, Weight tokens) : solver(index,tokens) {
        cells[13].literal = 1;
    }

    void calculate(unsigned mode) {
        auto const& table = mode ? solver.lex.whole : solver.lex.clipped;
        for (unsigned i = 13; i-- > 0;) {
            auto& here = cells[i];
            here.literal = 0;
            here.error = 0;
            for (unsigned j = i+1; j <= 13; ++j) {
                auto const& f = solver.freqs[table[slot(i,j)]];
                auto const& scale = solver.powers[j-i];
                auto const& suffix = cells[j];
                if (f.best) {
                    scratch = scale*f.best;
                    mpz_addmul(here.literal.get_mpz_t(),scratch.get_mpz_t(),suffix.literal.get_mpz_t());
                    mpz_addmul(here.error.get_mpz_t(),scratch.get_mpz_t(),suffix.error.get_mpz_t());
                }
                if (auto d = f.equal-f.best+f.changed) {
                    scratch = scale*d;
                    mpz_addmul(here.error.get_mpz_t(),scratch.get_mpz_t(),suffix.literal.get_mpz_t());
                }
            }
        }
        scores[2*mode] = cells[0].literal;
        scores[2*mode+1] = cells[0].score(325);
    }

    template<typename Emit>
    void search(Domain const& row, Cutoffs const& minimum, unsigned active, Emit const& send) {
        ++nodes;
        solver.fill(row);
        for (unsigned b = 0; b < 2; ++b)
            if (active & (3u<<(2*b))) calculate(b);
        for (unsigned i = 0; i < 4; ++i)
            if ((active&(1u<<i)) && scores[i] < *minimum[i]) active ^= 1u<<i;
        if (!active) return;
        unsigned at = 0;
        int choices = 1;
        for (unsigned j = 0; j < 4; ++j) {
            auto n = std::popcount(row[j]);
            if (n > choices) {
                at = j;
                choices = n;
            }
        }
        if (choices == 1) {
            ++leaves;
            send(row,active,scores);
            return;
        }
        Domain part = row;
        for (int j = 0; j < choices/2; ++j) part[at] &= part[at]-1;
        search(part,minimum,active,send);
        part[at] ^= row[at];
        search(part,minimum,active,send);
    }
};

struct Contest {
    Number floor;
    Mask origin{};
    uint64_t equals = 0, better = 0, found = 0;
    Winner top;

    void include(Mask const& row, Number const& score) {
        if (score < floor) return;
        equals += score == floor;
        better += score > floor;
        found += origin == row && score == floor;
        top.insert(row,score,1);
    }

    void combine(Contest const& item) {
        equals += item.equals;
        better += item.better;
        found += item.found;
        if (item.top.ties) top.insert(item.top.row,item.top.score,item.top.ties);
    }
};

using Contests = std::array<Contest,4>;

inline void solve(Limits& limits, Values const& values, Entry const& row, std::vector<Contests>& results) {
    Cutoffs lower{};
    for (auto id : row.indices) {
        for (unsigned j = 0; j < 4; ++j) {
            auto const& floor = results[id][j].floor;
            if (!lower[j] || floor < *lower[j]) lower[j] = &floor;
        }
    }
    limits.search(row.box,lower,15,[&](Domain const& d, unsigned chosen, Scores const& scores) {
        auto text = expand(values,d);
        for (auto id : row.indices)
            for (unsigned j = 0; j < 4; ++j)
                if (chosen&(1u<<j)) results[id][j].include(text,scores[j]);
    });
}
}
