#include "../src/joint.hpp"
#include <cassert>
#include <random>
#include <set>

int main() {
    std::mt19937 random(1970);
    Pattern p("XbACDbEF");
    std::string pool = "AFEDC";
    for (size_t width = 1; width <= pool.size(); ++width) {
        Assignments test(p, pool, width);
        for (int trial = 0; trial < 150; ++trial) {
            auto text = p.symbols;
            for (auto& c : text) c = static_cast<char>('A' + random() % 3);
            text[5] = text[1];
            auto target = text.substr(0, width);
            std::set<std::string> exact, observed;
            auto order = pool;
            std::ranges::sort(order);
            do {
                auto signs = order.substr(0, width);
                if (project(p, text, signs) == target) exact.insert(signs);
            } while (std::next_permutation(order.begin(), order.end()));
            test.each(target, test.masks(text), [&](size_t i) {
                auto inserted = observed.insert(test.values.at(i).signs);
                assert(inserted.second);
            });
            assert(exact == observed);
        }
    }
    Pattern short_code("ABCAB"), long_code("DAEBF");
    auto a = usage(short_code, "EASEA");
    auto b = usage(long_code, "SEAAE", "AB");
    assert(deficit(a, b, usage(Pattern("ABCDEF"), "EEAASS")) == 0);
    assert(deficit(a, b, usage(Pattern("ABCD"), "ESAA")) == 2);
}
