#include "../../src/separators/pattern.hpp"
#include <cassert>
#include <set>

using namespace separators;

int main() {
    Cohort sample{"mini",{{"BAAA",9},{"ABBB",2},{"BBBA",3}},{{"AAAA",3},{"ABBA",7},{"BBAA",4}},{4,1}};
    std::set<Matching> found;
    unsigned c = 0, e = 0;
    enumerate([&](Matching const& links) {
        assert(found.insert(links).second);
        unsigned used = 0;
        for (auto [a,b] : links) {
            assert(a < b && b < 10);
            used |= (1u << a) | (1u << b);
        }
        assert(std::popcount(used)==6);
        Weight count = 0, total = 0;
        for (auto const& [x,n] : sample.first)
            for (auto const& [y,m] : sample.last)
                for (unsigned i = 0; i < 2; ++i)
                    for (unsigned j = 0; j < 2; ++j) {
                        auto text = x + char('A'+i) + char('A'+j) + y;
                        auto w = n*m*sample.initials[i]*sample.initials[j];
                        total += w;
                        if (std::ranges::all_of(links,[&](Pair p) {return text[p.first]==text[p.second];})) count += w;
                    }
        assert(total == sample.total());
        assert(weight(sample,links)==count);
        c += cross(links);
        e += same_ends(links);
    });
    assert(found.contains(observed));
    assert(found.size()==3150 && c==288 && e==6);
}
