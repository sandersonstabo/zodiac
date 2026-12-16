#include "../../src/short/solver.hpp"
#include <cassert>
#include <random>

int main() {
    using namespace shortwords;
    spacing::Frequencies words;
    std::mt19937 rng(182);
    for (unsigned i = 0; i < 6000; ++i) {
        unsigned n = 1+rng()%16;
        std::string x(n,'A');
        for (auto& c : x) c += rng()%4;
        words[x] += 1+rng()%500;
    }
    words["ABCDABADADCAB"] = 15;
    Corpus corpus(words,{13});
    std::string pattern(Arrangement::original);
    for (unsigned order = 0; order < 5; ++order) {
        if (order) std::shuffle(pattern.begin(),pattern.end(),rng);
        Arrangement route(pattern);
        Lexicon lex(corpus,route);
        for (auto const& tile : lex.entries) {
            for (unsigned trial = 0; trial < 72; ++trial) {
                Values vals;
                Domain row;
                for (unsigned j = 0; j < 4; ++j) {
                    vals[j] = rng()%4;
                    row[j] = 1+rng()%15;
                }
                Mask full;
                for (unsigned i = 0; i < full.size(); ++i) {
                    unsigned j = repeated.find(pattern[i]);
                    full[i] = j<4 ? 1u<<vals[j] : row[single.find(pattern[i])];
                }
                assert(full == route.apply(expand(vals,row)));
                auto sets = spacing::Options(full).subspan(tile.start,tile.end-tile.start);
                auto expected = tile.forms.restricted(sets);
                auto found = tile.score(tile.code(vals),row);
                Stats correct{expected.equal,expected.different,tile.forms.count(expected.first),tile.forms.count(expected.near)};
                assert(found == correct);
            }
        }
        Solver solver(lex,corpus.tokens);
        boxes::Store reference(corpus);
        for (unsigned k = 0; k < 180; ++k) {
            Domain domain;
            Values v;
            for (unsigned j = 0; j < 4; ++j) {
                domain[j] = (k%2 == 0 ? 1+rng()%15 : spacing::alphabet ^ (rng()%8));
                v[j] = rng()%4;
            }
            solver.start(v);
            solver.fill(domain);
            for (bool whole : {false,true}) {
                auto const& actual = solver.run(domain,whole);
                auto expected = reference.run({13,whole,{}},route.apply(expand(v,domain)));
                assert(actual.mass.literal == expected.mass.literal);
                assert(actual.mass.error == expected.mass.error);
                assert(actual.best.literal == expected.literal.count);
                assert(actual.best.error == expected.error.count);
            }
        }
    }
}
