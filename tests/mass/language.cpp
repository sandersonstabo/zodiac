#include "../../src/mass/language.hpp"
#include <cassert>

namespace {
unsigned difference(std::string_view text, std::string_view proposed) {
    unsigned n = 0;
    for (size_t i = 0; i < text.size(); ++i) n += text[i] != proposed[i];
    return n;
}
}

int main() {
    Pattern x("abcabcabcabca");
    mass::Counter counter(x.symbols,"",x.distinct);
    mass::Pins fixed;
    fixed.add("ab","HK");
    mass::Family family(x,fixed,counter);
    mass::Neighborhood scan(family);
    std::vector<std::string> docs{"HKAHKAHKAHKAH","KHZKHZKHZKHZK","LLL"};
    for (unsigned j = 0; j < family.orders.size(); ++j) {
        auto word = family.rename(family.base.at(1),j);
        for (unsigned i = 0; i < word.size(); ++i) {
            auto mutant = word;
            mutant[i] = 'Y';
            docs.push_back(mutant+word);
        }
    }
    for (unsigned pass = 0; pass < 2; ++pass) {
        scan.restart();
        for (auto const& doc : docs) scan.scan(doc);
        for (unsigned j = 0; j < family.orders.size(); ++j) {
            mass::Tally expected;
            for (auto const& doc : docs) {
                unsigned before = expected.near;
                for (size_t i = 0; i+13 <= doc.size(); ++i) {
                    unsigned least = 14;
                    for (auto const& candidate : family.base) {
                        auto term = family.rename(candidate,j);
                        least = std::min(least,difference(std::string_view(doc).substr(i,13),term));
                    }
                    expected.exact += least == 0;
                    expected.near += least <= 1;
                }
                expected.documents += expected.near > before;
            }
            auto counted = scan.counts.at(j);
            assert(counted.exact == expected.exact && counted.near == expected.near);
            assert(counted.documents == expected.documents);
        }
    }
}
