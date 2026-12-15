#include "../../src/rotation/reading.hpp"

#include <cassert>
#include <random>

namespace {

int exhaustive(std::string const& x, std::string const& y, std::string const& text, edits::Bits locked) {
    auto signs = x + y;
    auto alphabet = Pattern(signs).distinct;
    int best = 1000;
    std::string key(alphabet.size(), 'A');
    auto search = [&](auto self, size_t i) -> void {
        if (i < key.size()) {
            for (char value = 'A'; value <= 'D' + int(i); ++value) {
                key[i] = value;
                self(self, i + 1);
            }
            return;
        }
        int cost = 0;
        for (unsigned j = 0; j < text.size(); ++j) {
            if (text[j] != '.' && text[j] != key[alphabet.find(signs[j])]) {
                if (locked & edits::single(j)) return;
                if (++cost >= best) return;
            }
        }
        for (char c : key) {
            std::string group;
            for (unsigned j = 0; j < key.size(); ++j) if (key[j] == c) group += alphabet[j];
            if (!rotations_fit(group, x, y)) return;
        }
        best = cost;
    };
    search(search, 0);
    return best;
}

void check(std::string const& x, std::string const& y, std::string const& text, edits::Bits locked) {
    edits::Model model(x, y);
    auto truth = exhaustive(x, y, text, locked);
    auto marked = edits::read(text);
    auto separate = edits::combine(edits::read(text.substr(0, x.size())),
        edits::read(text.substr(x.size()), x.size()));
    assert(marked == separate);
    for (int budget = 0; budget <= std::min(6, truth + 1); ++budget) {
        auto actual = model.minimum(marked, budget, locked);
        assert(actual.changes == std::min(truth, budget + 1));
        if (actual.changes > budget) continue;
        assert((actual.discarded & locked) == 0);
        auto full = model.witness(marked, actual);
        int mismatch = 0;
        for (unsigned i = 0; i < text.size(); ++i) {
            if (text[i] != '.' && text[i] != full[i]) {
                assert(!(edits::single(i) & locked));
                ++mismatch;
            }
        }
        assert(mismatch == truth);
    }
}

std::vector<std::string> variations(std::string const& guess, size_t width, bool locked) {
    if (guess.size() == width) return {guess};
    if (locked) return {};
    std::vector<std::string> options;
    if (guess.size() == width + 1) {
        for (size_t i = 0; i < guess.size(); ++i) options.push_back(std::string(guess).erase(i,1));
    }
    if (guess.size() + 1 == width) {
        for (size_t i = 0; i <= guess.size(); ++i) options.push_back(std::string(guess).insert(i,"."));
    }
    return options;
}

void aligned(std::string const& x, std::string const& y, std::string const& a, std::string const& b) {
    edits::Model model(x,y);
    auto cut = edits::single(x.size()) - 1;
    for (auto locked : {edits::Bits{},cut,~cut}) {
        auto left = edits::align(model,a,0,x.size(),3,locked);
        auto right = edits::align(model,b,x.size(),y.size(),3,locked);
        auto d = edits::cost(model,left,right,3,locked,true);
        int truth = 4;
        for (auto const& l : variations(a,x.size(),locked == cut))
            for (auto const& r : variations(b,y.size(),locked == ~cut)) {
                int gaps = int(a.size() != x.size()) + int(b.size() != y.size());
                truth = std::min(truth, gaps + exhaustive(x,y,l+r,locked));
            }
        assert(d == truth);
    }
}

}

int main() {
    std::mt19937 engine(7411);
    auto random = [&](int size, std::string const& pool) {
        std::string out;
        while (size--) out += pool[engine() % pool.size()];
        return out;
    };
    for (int trial = 0; trial < 350; ++trial) {
        auto x = random(2 + engine() % 5, "abcde");
        auto y = random(2 + engine() % 6, "abcde");
        auto text = random(x.size() + y.size(), "AABC.");
        check(x, y, text, 0);
        check(x, y, text, engine());
    }
    for (int trial = 0; trial < 55; ++trial) {
        auto a = random(2 + engine() % 3, "ABC.");
        auto b = random(2 + engine() % 3, "ABC.");
        aligned(random(3,"abcd"),random(3,"abcd"),a,b);
    }
    check("abaca", "cab", "AAAAAAAA", 0);
    check("abca", "cb", "AAAAAA", 0);
    std::string plain = "ABCDEFGHIJKLMNOPQRSTUVWXYZ";
    edits::Model saturated(plain, "0");
    auto reading = edits::read(plain);
    auto unchanged = saturated.minimum(reading, 0);
    assert(unchanged.changes == 0);
    assert(saturated.witness(reading, unchanged).starts_with(plain));
}
