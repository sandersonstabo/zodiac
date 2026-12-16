#include "../../src/attestation/cover.hpp"
#include <cassert>
#include <map>
#include <random>

using namespace attestation;
using Terms = std::map<std::string,Prices>;

double direct(Terms const& words, std::string const& x, size_t k, size_t budget) {
    if (x.empty()) return 0;
    double best = infinity;
    for (auto& [w,cost] : words)
        if (x.starts_with(w) && budget >= (w.size()<=2) && cost[k] < infinity)
            best = std::min(best,cost[k]+direct(words,x.substr(w.size()),k,budget-(w.size()<=2)));
    return best;
}

void check(Dictionary const& lexicon, Terms const& words, std::string const& x) {
    Analysis a(lexicon,x);
    for (size_t k = 0; k < kinds; ++k) for (bool limit : {false,true}) {
        auto budget = limit ? 1 : 30;
        double cost = direct(words,x,k,budget);
        uint8_t edits = cost == infinity;
        if (edits) {
            auto test = [&](std::string const& y) {
                if (!y.empty()) cost = std::min(cost,direct(words,y,k,budget));
            };
            for (size_t i = 0; i <= x.size(); ++i) {
                for (char c : std::string_view("ABC")) {
                    auto y = x;
                    test(y.insert(i,1,c));
                    if (i < x.size()) test(x.substr(0,i)+c+x.substr(i+1));
                }
                if (i == x.size()) break;
                test(x.substr(0,i)+x.substr(i+1));
                if (i+1 < x.size()) {
                    auto y = x;
                    std::swap(y[i],y[i+1]);
                    test(y);
                }
            }
        }
        auto result = a.best(k,limit);
        assert(result.cost == cost && result.allowed() == (cost != infinity));
        if (result.allowed()) {
            assert(result.edits == edits);
            auto y = a.split(result);
            std::erase(y,' ');
            assert(cost == direct(words,y,k,budget));
        }
    }
}

int main() {
    Terms words{{"A",{12,9,8}},{"BA",{infinity,1,5}},{"CB",{9,4,2}},
                {"ABC",{5,4,infinity}},{"CBA",{7,3,7}},{"BAB",{1,8,3}},
                {"CCB",{2,infinity,3}},{"BCBAC",{1,9,5}},{"ABBAC",{2,5,7}}};
    Dictionary lexicon;
    for (auto& [w,p] : words) lexicon.add(w,p);
    for (auto s : {"ABACBB","ACBBCB","ABACCB","ABBCAB","ABABA","CBABACB","BABBCACB","C","BBCBABAB"})
        check(lexicon,words,s);
    std::mt19937 rng(65537);
    for (size_t i = 0; i < 1200; ++i) {
        std::string s(1+rng()%13,'A');
        for (auto& c : s) c = char('A'+rng()%3);
        check(lexicon,words,s);
    }
}
