#include "../src/reuse.hpp"

#include <cassert>
#include <cmath>

namespace {
template<class Lookup>
factors::Profile exhaustive(std::string masked, Lookup const& model) {
    factors::Profile best;
    best.fill(factors::impossible);
    std::string digits;
    for (char c : std::string_view("0123"))
        if (c == '0' || masked.find(c) != std::string::npos) digits += c;
    auto trial = masked;
    for (int i = 0; i < factors::power[digits.size()]; ++i) {
        int code = i;
        for (char variable : digits) {
            for (size_t k = 0; k < masked.size(); ++k)
                if (masked[k] == variable) trial[k] = 'A' + code % 26;
            code /= 26;
        }
        best[i % 26] = std::max(best[i % 26], model.score(trial));
    }
    return best;
}
}

int main() {
    language::Model ordinary({"EVERYLETTER", "MANYLETTERS", "REMEMBER", "NUMBER"});
    language::Model earlier({"THESELETTERS", "MANY", "SOMEONE"});
    language::Mixture slow{ordinary, earlier, earlier};
    language::Logs logs(ordinary, earlier);
    factors::Solver solver;
    std::mt19937_64 rng(143970);
    for (int trial = 0; trial < 95; ++trial) {
        std::string masked(1 + rng() % 40, 'A');
        for (char& c : masked) c += rng() % 26;
        assert(std::abs(logs.score(masked) - logs.scale * slow.score(masked, masked.size()).author)
               <= masked.size() * 0.5);
        for (int j = 0; j < 8; ++j) masked[rng() % masked.size()] = '0' + rng() % (1 + trial % 3);
        assert(solver.solve(masked, logs) == exhaustive(masked, logs));
    }
    for (std::string masked : {"0A0123Z3", "13B2CDU333", "3Q2S0Y", "3AA02A1", "Z03ND2T1FA30", "01233210"}) {
        auto profile = solver.solve(masked, logs);
        assert(profile == exhaustive(masked, logs));
        for (int hook = 0; hook < 26; ++hook) {
            auto completed = reuse::complete(masked, hook, logs);
            assert(logs.score(completed) == profile[hook]);
        }
    }
    auto texts = reuse::Messages::printed();
    auto reference = texts.known(Solution("z408"));
    for (int i = 0; i < 100; ++i) {
        auto shuffled = reuse::permute(texts, reference, true, rng);
        for (auto s : {texts.x, texts.y}) {
            std::string first, second;
            for (unsigned char c : s) {
                first += reference.at(c);
                second += shuffled.at(c);
                assert(!reference.at(c) == !shuffled.at(c));
            }
            std::sort(first.begin(), first.end());
            std::sort(second.begin(), second.end());
            assert(first == second);
        }
    }
    auto input = texts.apply(reference);
    auto result = reuse::Search{}.run(input, logs);
    auto direct = result[0];
    auto left = exhaustive(input.x, logs), right = exhaustive(input.y, logs);
    int best = factors::impossible;
    for (int h = 0; h < 26; ++h) best = std::max(best, left[h] + right[h]);
    assert(best == direct.both.score);
    for (auto row : result) {
        assert(row.both.score >= best);
        assert(row.both.score <= row.x.score + row.y.score);
    }
}
