#include "score.hpp"
#include "../reading.hpp"
#include <iostream>
#include <tuple>

namespace turns {
using Bucket = std::tuple<unsigned,unsigned,unsigned,unsigned>;

struct Census {
    std::map<Bucket,unsigned> weights;

    void observe(Observation const& o) {
        Measures v(o);
        ++weights[{v.low.breaks,v.low.skips,v.affected,v.turns}];
    }

    void report(std::string const& code, std::string const& view, std::string const& subset) const {
        for (auto const& [bucket,count] : weights) {
            auto [b,s,l,t] = bucket;
            std::cout << code << '\t' << view << '\t' << subset << '\t' << b << '\t' << s
                      << '\t' << l << '\t' << t << '\t' << count << '\n';
        }
    }
};

Observation fromShort(Observation both, Observation const& standalone) {
    for (unsigned j = 0; j<both.cycles.size(); ++j)
        both.cycles[j].steps = standalone.cycles[j].steps;
    return both;
}

void compare(std::string const& code, std::string const& view, std::string_view text) {
    auto plain = Solution(code).decode(text);
    std::map<std::string,Census> distributions;
    for (unsigned a = 0; a+13<=text.size(); ++a) {
        auto x = text.substr(a,13);
        Key base{};
        if (!assign(base,x,std::string_view(plain).substr(a,13))) throw std::logic_error("Inconsistent key");
        auto standalone = projection(base,x,"");
        distributions["short"].observe(standalone);
        auto distinct = Pattern(x).distinct;
        for (unsigned b = 0; b+32<=text.size(); ++b) {
            if (a<b+32 && b<a+13) continue;
            auto y = text.substr(b,32);
            if (std::ranges::count_if(distinct,[&](char c){return y.find(c)!=text.npos;})!=5) continue;
            auto whole = base;
            if (!assign(whole,y,std::string_view(plain).substr(b,32))) throw std::logic_error("Inconsistent control pair");
            auto full = projection(whole,x,y);
            distributions["both"].observe(full);
            distributions["known"].observe(fromShort(full,standalone));
            for (unsigned i : {11,12,15,16,17,18}) {
                auto masked = base;
                if (!assign(masked,y.substr(23,7),std::string_view(plain).substr(b+23,7)) ||
                    !assign(masked,y.substr(i-1,6),std::string_view(plain).substr(b+i-1,6)))
                    throw std::logic_error("Inconsistent partial key");
                auto o = projection(masked,x,y);
                distributions["I"+std::to_string(i)].observe(o);
                auto shortOnly = fromShort(o,standalone);
                distributions["known_short"].observe(shortOnly);
                if (distinct.size()<=10) distributions["repeated"].observe(shortOnly);
            }
        }
    }
    for (unsigned j = 0; j+32<=text.size(); ++j) {
        auto y = text.substr(j,32);
        Key key{};
        if (!assign(key,y,std::string_view(plain).substr(j,32))) throw std::logic_error("Inconsistent long key");
        distributions["long"].observe(projection(key,"",y));
    }
    for (auto const& [label,dist] : distributions) dist.report(code,view,label);
}
}

int main() {
    std::cout << "cipher\tview\tportion\tbreaks\tskips\taffected\tturns\tpairs\n";
    auto x = read_pattern("z408").symbols.substr(0,390);
    auto y = read_pattern("z340").symbols;
    turns::compare("z408","printed",x);
    turns::compare("z340","printed",y);
    turns::compare("z340","reading",in_order(y,reading_order("z340")));
}
