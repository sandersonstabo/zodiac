#include "../src/lapses.hpp"

#include <cassert>

int main() {
    using namespace lapses;
    for (std::string symbols : {"A","AB","ABC","ABCD","ABCDE"}) {
        auto chars = symbols+char{};
        for (unsigned i = 0; i < 1553; ++i) {
            std::string sample;
            for (unsigned n = i; n; n /= chars.size()) sample += chars[n%chars.size()];
            auto actual = cycle(symbols,sample);
            unsigned best = unreachable, count = 0;
            do {
                unsigned cost = 0;
                for (size_t k = 0; k < sample.size(); ++k)
                    cost += sample[k] && sample[k] != symbols[k%symbols.size()];
                if (cost < best) {
                    best = cost;
                    count = 0;
                }
                if (cost == best) ++count;
            } while (std::next_permutation(symbols.begin(),symbols.end()));
            assert(actual && actual->cost == best && actual->count == count);
        }
    }
    assert(cycle(".AB","AAB")->cost == 1);
    assert(cycle(".AB","...")->cost == 2);
    assert(!cycle("",std::string(1,0)));
    Alphabet map;
    map[0] = "12";
    map[1] = "3";
    std::vector<Item> items{{0,1,'1','A','A'},{1,3,'2','A','B'},
                            {2,0,'3','B','A'},{3,2,'1','A','A'}};
    Trial t(map,items,true);
    assert(t.decision(1) == "10");
    assert(t.sequences(1)[0] == "11");
    assert(t.sequences(1)[1] == std::string("3\0",2));
    assert(t.sequences(2)[0] == std::string("\0""112",4));
    assert(evaluate(t,2)->total == 1);
    assert(evaluate(t,3)->total == 1);
    auto p = Population{"AAACCB","AC"};
    assert(p.choices() == 15 && p.together() == 4);
}
