#include "../../src/reversal/orders.hpp"
#include <cassert>
#include <set>

using namespace reversal;

unsigned errors(std::string const& x, std::string const& w) {
    unsigned remaining = x.size();
    for (char c : Pattern(x).distinct) {
        unsigned n[26]{};
        for (unsigned j = 0; j < x.size(); ++j) if (x[j] == c) ++n[w[j]-'A'];
        remaining -= *std::max_element(n,n+26);
    }
    return remaining;
}

void compare_all(std::string const& text, Orders const& orders) {
    Subtotals result;
    std::vector<Count> literal(trials), near(trials);
    phrases(text,[&](Phrase const& phrase, unsigned) {
        result.process(orders,phrase);
        std::set<std::string> seen;
        std::vector<unsigned> best(trials,100), within(trials,100);
        unsigned last = 0;
        phrase.orientations([&](auto const& word, unsigned n) {
            assert(last <= n);
            last = n;
            assert(seen.insert(word).second);
            for (unsigned i = 0; i < trials; ++i) {
                auto cost = errors(orders.sample[i].signs,word);
                if (!cost) best[i] = std::min(best[i],n);
                if (cost <= 1) within[i] = std::min(within[i],n);
            }
        });
        assert(seen.size() == (1u << phrase.movable.size()));
        for (unsigned i = 0; i < trials; ++i) {
            if (best[i] < 100) literal[i].add(best[i]);
            if (within[i] < 100) near[i].add(within[i]);
        }
    });
    assert(result.windows);
    for (unsigned i = 0; i < trials; ++i) {
        assert(result.full[orders.sample[i].id].saved == literal[i]);
        assert(result.regions[i].tolerance.saved == near[i]);
    }
}

int main() {
    Orders orders("AENz0K0M0[NAM");
    std::vector<unsigned> counts(patterns);
    Coincidences("AAAAAAAAAAAAA").enumerate(orders.map,true,[](auto,auto){},
        [&](unsigned i) { ++counts.at(i); });
    assert(std::ranges::all_of(counts,[](auto x){return x == 1;}));
    compare_all("ABC DEFGHIJKLM N",orders);
    compare_all("LAL LA LA LA LA LA LA",orders);
    compare_all("ABCD EFE G EH CAG",orders);
    compare_all("AAA BCDDD EFGH I",orders);
    compare_all("AAA B CDD F GHIJG",orders);
    compare_all("AA ABB BCC CD DEE",orders);
    compare_all("BE AN EASY ONE IN PARADICE DEATH",orders);
    std::vector<std::pair<unsigned,std::string>> fragments;
    phrases("ABCDEFGHIJKLM LIFE WILL BE AN EASY ONE IN PARADICE DEATH",[&](Phrase const& p, unsigned at) {
        fragments.emplace_back(at,p.spaced());
    });
    assert((fragments == std::vector<std::pair<unsigned,std::string>>{
        {21,"BE AN EASY ONE IN"},{29,"ONE IN PARADICE"},{34,"PARADICE DEATH"}}));
    auto x = orders.sample.front().signs;
    std::string y = "C9J|#Ok[AMf8?ORTGX6FDVj%HCELzPW9";
    UnitCheck units(x,y);
    auto allowed = units.run({{1,0,"BRFDGIGJGKFBJ"}});
    assert(allowed.cycling.any && allowed.direct_units.direct);
}
