#include "../../src/boxes/solver.hpp"
#include "../../src/spacing/solver.hpp"
#include <cassert>

namespace boxes {
void index_check() {
    Frequencies entries;
    for (char a = 'A'; a <= 'L'; ++a) for (char b = 'A'; b <= 'N'; ++b)
        for (char c = 'A'; c <= 'G'; ++c) entries[std::string{a,b,c}] = 3*(a+b+c)%73+1;
    Index index(entries,3);
    std::array<uint32_t,6> options{bit('A'),bit('F')|bit('G'),bit('B')|bit('D')|bit('L'),alphabet,
                                    alphabet-bit('A')-bit('E'),bit('Z')};
    for (auto a : options) for (auto b : options) for (auto c : options) {
        Sets sets{a,b,c};
        auto fast = index.restricted(sets);
        Hits slow;
        for (size_t i = 0; i < index.size(); ++i) {
            unsigned d = 0;
            Weight ways = 1;
            for (size_t j = 0; j < 3; ++j) {
                if (sets[j] & bit(index[i].text[j])) continue;
                ++d;
                ways = std::popcount(sets[j]);
            }
            if (!d) {
                slow.equal += index.count(i);
                if (slow.first == absent) slow.first = i;
            } else if (d == 1) {
                slow.different += ways*index.count(i);
                if (slow.near == absent) slow.near = i;
            }
        }
        assert(fast.first == slow.first && fast.near == slow.near);
        assert(fast.equal == slow.equal && fast.different == slow.different);
    }
}

void test_box() {
    Frequencies words{{"A",2},{"B",1},{"C",3},{"ABC",8},{"CAB",4},{"ACA",4},{"AB",11},{"CABC",9}};
    Corpus corpus(words,{4});
    Store store(corpus);
    spacing::Store memory(corpus);
    for (bool whole : {false,true}) {
        std::string letters = "ABC";
        Shape shape{4,whole,{}};
        if (whole) shape.words.emplace_back(1,3);
        for (uint32_t a = 1; a < 8; ++a) for (uint32_t b = 1; b < 8; ++b) {
            Sets row{a,bit('A'),bit('B'),b};
            auto result = store.run(shape,row);
            Number plain = 0, soft = 0, top = 0, noisy = 0;
            for (char x : letters) for (char y : letters) if ((a&bit(x)) && (b&bit(y))) {
                std::string text{x,'A','B',y};
                if (whole) {
                    Number fixed = words["AB"]*corpus.tokens;
                    Number u = words[text.substr(0,1)], v = words[text.substr(3,1)];
                    Number exactWord = u*v*fixed;
                    plain += exactWord;
                    soft += exactWord*50 + fixed*((6-u)*v+(6-v)*u);
                    top = std::max(top,exactWord);
                    noisy = top*50;
                } else {
                    Window w(memory,text);
                    plain += w.paths().total.literal;
                    soft += w.noisyMass();
                    top = std::max(top,w.paths().literal.count);
                    noisy = std::max(noisy,std::max(Number(w.k()*w.paths().literal.count),w.paths().error.count));
                }
            }
            assert(result.mass.literal == plain && result.mass.score(shape.k()) == soft);
            assert(result.literal.count == top);
            assert(std::max(result.error.count,Number(shape.k()*result.literal.count)) == noisy);
            for (auto const& path : {result.literal,result.best(shape.k(),true)}) {
                for (size_t i = 0; i < row.size(); ++i) assert(row[i]&bit(path.display[i]));
            }
        }
    }
}
}

int main() {
    boxes::index_check();
    boxes::test_box();
}
