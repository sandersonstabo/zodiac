#include "../src/validation.hpp"

#include <cassert>
#include <map>

namespace {
std::vector<int> profile(std::string_view cipher) {
    std::map<char, int> counts;
    for (auto c : cipher) ++counts[c];
    std::vector<int> result;
    for (auto pair : counts) result.push_back(pair.second);
    std::ranges::sort(result);
    return result;
}

bool possible(std::string const& plain) {
    std::array<int, 26> counts{};
    int pairs = 0;
    for (auto c : plain) pairs += (++counts[c - 'A'] % 2 == 0);
    if (plain.size() == 32) return pairs >= 3;
    for (auto count : counts)
        if (count >= 3 && pairs - (count % 2 ? 1 : 2) >= 3) return true;
    return false;
}

void check_models() {
    std::string normalized;
    language::append_letters(normalized, "BB-x ! 23 C'a?");
    assert(normalized == "BBXCA");
    language::Model model({"AAAAB", "AAB", "XB"});
    assert(model.probability("AAAA", 'B') > model.probability("CCCC", 'B'));
    for (std::string context : {"", "B", "AB", "AAA", "AAAA", "BBBBAAAAB"}) {
        double sum = 0;
        for (char c = 'A'; c <= 'Z'; ++c) sum += model.probability(context, c);
        assert(std::abs(sum - 1) < 1e-9);
    }
    language::Mixture same{model, model, model};
    auto s = same.score("ABA", 3);
    assert(std::abs(s.peer - s.english) < 1e-9);
    std::vector<trials::Candidate> candidates;
    for (std::string c : {"ABA", "AAB", "CCC", "ABB", "ACC", "BAAA"}) candidates.push_back({c, same.score(c, 3)});
    auto ranks = validation::evaluate(Repeats("121"), "ABA", same, candidates);
    assert(ranks[0].eligible && ranks[0].compatible == 1);
    assert(ranks[1].compatible == 4 && ranks[3].compatible == 5);
    auto modified = validation::evaluate(Repeats("121"), "AAB", same, candidates);
    assert(!modified[0].eligible && modified[1].eligible);
    assert((validation::Rank{3, 0, 2, true}.position() == 2));
    validation::Summary summary;
    summary.add({0, 0, 0, true});
    summary.add({1, 1, 0, true});
    summary.add({2, 2, 0, false});
    assert(summary.median() == 2);
    summary.add({0, 0, 0, false});
    assert(summary.median() == 0);
}
}

int main() {
    check_models();
    auto a = slips::evaluate(Repeats("ZZZ"), "ABO");
    assert(a.errors == 2 && a.similar == 1);
    auto b = slips::evaluate(Repeats("ZZZ"), "PPP");
    assert(b.errors == 0);
    std::mt19937_64 random(2680);
    for (std::string code : {"z408", "z340"}) {
        auto text = read_solution(code);
        for (int width : {13, 32}) {
            auto expected = profile(read_pattern(width == 13 ? "z13" : "z32").symbols);
            for (size_t i = 0; i + width <= text.size(); ++i) {
                auto part = text.window(i, width);
                auto cipher = trials::plant(part.literal, random);
                assert(cipher.has_value() == possible(part.literal));
                if (cipher) {
                    assert(Pattern(*cipher).matches(part.literal));
                    assert(profile(*cipher) == expected);
                }
                Repeats fit(part.cipher);
                assert(slips::evaluate(fit, part.conventional, 32).errors == fit.with_gap(part.conventional));
                auto other = text.window(0, width + (i % 3) - 1);
                assert(slips::evaluate(fit, other.literal, 32).errors == fit.with_gap(other.literal));
            }
        }
    }
    std::string shared = "WITHT";
    std::string message = "THEANSWERISWITHINTHEANSWERITSELF";
    auto joint = trials::plant(message, random, shared);
    assert(joint && trials::signature(*joint, message) == shared);
    assert(Pattern(*joint).matches(message));
}
