#include "score.hpp"
#include <iostream>

int main() {
    using namespace turns;
    auto x = read_pattern("z13").symbols, y = read_pattern("z32").symbols;
    std::cout << "fill\tr\ti\tbreaks\tskips\tskips_at_breaks\tbreaks_at_skips\taffected\tturns\trotations\n";
    for (char e = 'A'; e<='Z'; ++e) for (char h = 'A'; h<='Z'; ++h) {
        std::string w = "A?MNOTONO?MAN";
        w[1]=e;
        w[9]=h;
        Key shortKey{};
        if (!assign(shortKey,x,w)) throw std::logic_error("An inconsistent completion");
        for (unsigned r = 0; r+7<=y.size(); ++r) for (unsigned i = 0; i+6<=y.size(); ++i) {
            if (r+7>i && i+6>r) continue;
            Key key = shortKey;
            if (!assign(key,y.substr(r,7),"RADIANS") || !assign(key,y.substr(i,6),"INCHES")) continue;
            auto o = projection(key,x,y);
            Measures v(o);
            Measures full(projection(fill(key,x,y),x,y));
            if (v.low!=full.low || v.skipsAtBreaks!=full.skipsAtBreaks || v.breaksAtSkips!=full.breaksAtSkips)
                throw std::logic_error("No matching full completion");
            std::cout << e << h << '\t' << r+1 << '\t' << i+1 << '\t' << v.low.breaks << '\t' << v.low.skips << '\t'
                << v.skipsAtBreaks << '\t' << v.breaksAtSkips << '\t' << v.affected << '\t' << v.turns << '\t';
            bool first = true;
            for (unsigned l = 0; l<26; ++l) {
                auto q = solve(o.cycles[l]);
                if (q.byBreak.minimum) {
                    if (!first) std::cout << ',';
                    std::cout << char('A'+l) << ':' << q.byBreak.order;
                    if (!q.together()) std::cout << '/' << q.bySkip.order;
                    first = false;
                }
            }
            std::cout << '\n';
        }
    }
}
