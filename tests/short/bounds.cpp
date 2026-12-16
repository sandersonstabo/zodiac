#include "../../src/short/bounds.hpp"
#include <cassert>
#include <random>

using namespace shortwords;

int main() {
    spacing::Frequencies counts;
    std::mt19937 rng(18231);
    for (unsigned i = 0; i < 1100; ++i) {
        auto n = 1+rng()%15;
        std::string text(n,'A');
        for (auto& c : text) c += rng()%3;
        counts[text] += 1+rng()%23;
    }
    Corpus corpus(counts,{13});
    Lexicon lex(corpus);
    Limits limits(lex,corpus.tokens);
    boxes::Store reference(corpus);
    for (unsigned trial = 0; trial < 130; ++trial) {
        Values v;
        Domain d;
        for (unsigned j = 0; j < 4; ++j) {
            v[j] = rng()%3;
            d[j] = trial%3 ? 1+rng()%7 : 7;
        }
        limits.solver.start(v);
        std::vector<std::pair<Mask,Scores>> readings;
        for (unsigned n = 0; n < 81; ++n) {
            unsigned t = n;
            Domain point;
            bool feasible = true;
            for (unsigned j = 0; j < 4; ++j) {
                point[j] = 1u<<(t%3);
                t /= 3;
                if (!(point[j]&d[j])) feasible = false;
            }
            if (!feasible) continue;
            auto text = expand(v,point);
            Scores exact;
            for (unsigned b = 0; b < 2; ++b) {
                auto r = reference.run({13,bool(b),{}},text);
                exact[2*b] = r.mass.literal;
                exact[2*b+1] = r.mass.score(325);
            }
            readings.emplace_back(text,exact);
        }
        std::vector<Contests> board(3);
        for (auto& set : board) {
            for (unsigned j = 0; j < 4; ++j) {
                auto const& [text,score] = readings[rng()%readings.size()];
                set[j].floor = score[j];
                set[j].origin = text;
            }
        }
        auto control = board;
        for (auto& set : control)
            for (auto const& [text,score] : readings)
                for (unsigned j = 0; j < 4; ++j) set[j].include(text,score[j]);
        solve(limits,v,{d,{0,1,2}},board);
        for (unsigned i = 0; i < board.size(); ++i)
            for (unsigned j = 0; j < 4; ++j) {
                auto const& answer = board[i][j];
                auto const& wanted = control[i][j];
                assert(answer.top.score == wanted.top.score);
                assert(answer.top.ties == wanted.top.ties);
                assert(answer.top.row == wanted.top.row);
                assert(answer.equals == wanted.equals);
                assert(answer.better == wanted.better);
                assert(answer.found == 1);
            }
    }
}
