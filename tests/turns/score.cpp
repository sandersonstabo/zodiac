#include "../../src/turns/score.hpp"
#include <cassert>
#include <random>

using namespace turns;

Score literal(std::string const& wheel, std::string const& sequence) {
    Score score;
    for (size_t k = 1; k<sequence.size(); ++k) {
        auto start = wheel.find(sequence[k-1]);
        assert(start!=wheel.npos);
        auto j = (start+1)%wheel.size();
        bool broken = false;
        while (wheel[j]!=sequence[k]) {
            broken = true;
            ++score.skips;
            j = (j+1)%wheel.size();
        }
        score.breaks += broken;
    }
    return score;
}

int main() {
    std::mt19937 gen(8889);
    for (unsigned i = 0; i<500; ++i) {
        std::string wheel = std::string("ABCDEF").substr(0,1+gen()%6);
        std::string x,y;
        for (unsigned j = gen()%17; j; --j) x += wheel[gen()%wheel.size()];
        for (unsigned j = gen()%26; j; --j) y += wheel[gen()%wheel.size()];
        Cycle c{wheel,{}};
        for (auto const& message : {x,y}) {
            char last = 0;
            for (char sign : message) {
                c.add(sign,last);
                last = sign;
            }
        }
        auto result = solve(c);
        Score bySkip{999,999}, byBreak{999,999};
        auto cut = gen()%(1u<<wheel.size());
        auto restrict = [&](std::string s) {
            std::erase_if(s,[&](char sign){return cut&(1u<<(sign-'A'));});
            return s;
        };
        auto sx = restrict(x), sy = restrict(y);
        do {
            Score value = literal(wheel,x);
            value += literal(wheel,y);
            assert(value==evaluate(wheel,c.steps));
            auto reduced = restrict(wheel);
            Score partial = literal(reduced,sx);
            partial += literal(reduced,sy);
            assert(value.skips>=partial.skips && value.breaks>=partial.breaks);
            byBreak = std::min(byBreak,value);
            bySkip = std::min(bySkip,Score{value.skips,value.breaks});
        } while (std::next_permutation(wheel.begin(),wheel.end()));
        assert(result.byBreak.minimum==byBreak.breaks && result.byBreak.other==byBreak.skips);
        assert(result.bySkip.minimum==bySkip.breaks && result.bySkip.other==bySkip.skips);
    }
}
