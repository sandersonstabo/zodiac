#include "../../src/runs/spelling.hpp"

#include <cassert>
#include <random>
#include <unordered_set>

namespace {
using namespace runs;
using Words = std::unordered_set<Text>;

Words step(Words const& base, View alphabet) {
    Words out = base;
    for (Text const& a : base) {
        for (size_t i = 0; i <= a.size(); ++i) {
            for (char c : alphabet) {
                out.insert(a.substr(0, i) + c + a.substr(i));
                if (i < a.size()) out.insert(a.substr(0, i) + c + a.substr(i + 1));
            }
            if (i < a.size()) out.insert(a.substr(0, i) + a.substr(i + 1));
            if (i + 1 < a.size()) out.insert(a.substr(0, i) + a[i + 1] + a[i] + a.substr(i + 2));
        }
    }
    return out;
}

void direct() {
    Form first{"ABACA", Test::Four, {}}, second{"AABBA", Test::Four, {}};
    Alphabet a{1, 1, 1, 1}, b{1, 2, 2, 3}, c{0, 1, 3, 1};
    first.add(Profile::Free, "");
    first.add(Profile::Early, "122");
    first.add(Profile::Late, "113");
    second.add(Profile::Free, "");
    second.add(Profile::Early, "23");
    Lookup table({first, second}, {a,b,c});
    std::array<std::array<Words, 3>, 3> known;
    Text alphabet = "ABCD";
    Text perm = alphabet;
    do {
        char x = perm[0], y = perm[1], z = perm[2];
        Text u{x,y,x,z,x}, v{x,x,y,y,x};
        known[0][0].insert(u);
        known[0][0].insert(v);
        if (x == 'A' && (y == 'B' || y == 'C') && (z == 'B' || z == 'C')) known[1][0].insert(u);
        if ((x == 'B' || x == 'C') && y == 'D') known[1][0].insert(v);
        if ((x == 'B' || x == 'D') && (y == 'B' || y == 'D') && z == 'C') known[2][0].insert(u);
    } while (std::next_permutation(perm.begin(), perm.end()));
    for (auto& group : known) {
        group[1] = step(group[0], alphabet);
        group[2] = step(group[1], alphabet);
    }
    for (int n = 3; n <= 7; ++n) {
        for (int i = 0; i < (1 << (2 * n)); ++i) {
            Text word;
            for (int j = 0; j < n; ++j) word += alphabet[(i >> (2 * j)) & 3];
            auto key = signature(word);
            std::array<int, 3> seen{3, 3, 3};
            if (table.possible(key)) table.find(key, word, [&](Test t, Profile p, Hit const& hit) {
                assert(t == Test::Four);
                auto j = size_t(p);
                assert(seen[j] == 3);
                assert(known[j][0].contains(hit.example));
                seen[j] = hit.distance;
            });
            for (size_t j = 0; j < known.size(); ++j) {
                int d = 0;
                while (d < 3 && !known[j][d].contains(word)) ++d;
                assert(seen[j] == d);
            }
        }
    }
}

void windows() {
    std::mt19937 rng(473);
    for (unsigned k = 1; k <= 26; ++k) {
        Text word;
        for (size_t i = 0; i < 400; ++i) word += char('A' + rng() % k);
        for (auto [lo, hi] : {std::pair{1, 15}, std::pair{11, 15}, std::pair{9, 9}}) {
            std::map<std::pair<size_t, size_t>, int> seen;
            stream(word, lo, hi, [&](size_t i, size_t n, uint64_t key) {
                assert(signature(View(word).substr(i, n)) == key);
                ++seen[{i, n}];
            });
            for (auto n = size_t(lo); n <= size_t(hi); ++n)
                for (size_t i = 0; i + n <= word.size(); ++i)
                    assert(seen.at(std::pair(i, n)) == 1);
        }
    }
}

void planted() {
    Form f{"ABCADBDDDCCAD", Test::Five, {}};
    f.add(Profile::Free, "");
    Alphabet any;
    any.fill(1);
    Lookup table({f}, {any, {}, {}});
    Text base = "XYZXWYWWWZZXW";
    auto one = step({base}, "CXWYZ");
    auto two = step(one, "CXWYZ");
    for (auto const& word : two) {
        int got = 3;
        auto key = signature(word);
        if (table.possible(key)) table.find(key, word, [&](Test t, Profile p, Hit const& hit) {
            assert(t == Test::Five && p == Profile::Free);
            got = hit.distance;
        });
        assert(got <= (base == word ? 0 : one.contains(word) ? 1 : 2));
    }
}
}

int main() {
    windows();
    direct();
    planted();
}
