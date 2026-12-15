#include "../../src/separators/transfer.hpp"
#include "../../src/rotation/edits.hpp"
#include <cassert>
#include <random>

using namespace separators;

void check(Transfer const& test, Layout const& model, edits::Model const& solver,
           std::string const& text, unsigned lock) {
    auto result = test.evaluate(text);
    auto fixed = edits::single(text.size()+lock)-1;
    auto input = edits::read(text);
    bool base = solver.minimum(input,0).changes == 0;
    assert(result.cycles == base);
    unsigned best = 3;
    for (auto const& order : model.positions) {
        for (auto const& placement : order) {
            if (!best) break;
            auto obs = edits::combine(input,edits::read(placement.text,text.size()));
            auto candidate = solver.minimum(obs,best-1,fixed);
            if (unsigned(candidate.changes) < best) {
                solver.witness(obs,candidate);
                best = candidate.changes;
            }
        }
    }
    assert(result.changes == best);
}

int main() {
    Cohort data{"mini",{{"BAAA",5},{"ABBA",2},{"ABBB",1}},{{"ABAB",9},{"AABA",2},{"BBBA",4}},{3,1}};
    Weight total = 0;
    std::map<std::string,Weight> yielded;
    join(data,[&](auto const& text, Weight n) {
        total += n;
        assert(yielded.emplace(text,n).second);
    });
    assert(total == weight(data,observed));
    assert(yielded.size()==6);
    std::mt19937 engine(27);
    std::string options = "RADINSCHEBCXZ";
    for (bool frame : {false,true}) {
        auto layout = shortened(frame);
        auto lock = frame ? 12 : 0;
        Transfer transfer(layout,lock);
        edits::Model independent(layout.x,layout.y);
        for (unsigned i = 0; i < 1024; ++i) {
            std::string text;
            for (unsigned j = 0; j < 7; ++j) text += options[engine()%options.size()];
            if (frame && i%2) {
                text[0] = 'D';
                text[5] = 'I';
                text[6] = 'A';
            }
            text += text[2];
            text += text[0];
            text += text[5];
            check(transfer,layout,independent,text,lock);
        }
    }
}
