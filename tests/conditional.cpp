#include "../src/conditional.hpp"

#include <cassert>

int main() {
    auto signs = reuse::Messages::printed();
    signs.y = "PD";
    auto key = signs.known(Solution("z340"));
    std::string targets, labels;
    for (int i = 0; i < 128; ++i) {
        if (!key[i]) continue;
        labels += char(i);
        if (signs.x.find(char(i)) != std::string::npos) targets += char(i);
    }
    auto score = [](std::string const& s) { return s[4] * s[2] + 5 * s[9] - s[7] + s[0] * s[3]; };
    int original = score(signs.apply(key).x);
    conditional::Space space(signs, key, "all");
    conditional::Tally aggregate, exhaustive;
    for (int prefix = 0; prefix < 26; ++prefix) aggregate.join(space.count(signs.x, score, prefix));
    auto assigned = key;
    do {
        for (size_t i = 0; i < targets.size(); ++i) assigned.at(targets[i]) = key.at(labels[i]);
        exhaustive.record(score(signs.apply(assigned).x), original, 1);
    } while (std::next_permutation(labels.begin(), labels.end()));
    assert(aggregate.assignments * 2 == exhaustive.assignments);
    assert(aggregate.higher * 2 == exhaustive.higher);
    assert(aggregate.ties * 2 == exhaustive.ties);
    assert(aggregate.higher && aggregate.ties);
}
