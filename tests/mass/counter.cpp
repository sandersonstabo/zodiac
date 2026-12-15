#include "../../src/mass/appearances.hpp"
#include <cassert>
#include <random>

namespace {
uint64_t brute(std::span<mass::Colors const> choices, mass::Colors used = 0) {
    if (choices.empty()) return 1;
    uint64_t count = 0;
    for (auto row = choices.front() & ~used; row; row &= row-1)
        count += brute(choices.subspan(1),used | (row & (0u-row)));
    return count;
}

std::string decode(std::string text, mass::Pins const& key) {
    for (auto& c : text) c = key[c];
    return text;
}

bool permitted(std::string const& x, std::string const& y, mass::Pins const& key) {
    auto signs = Pattern(x+y).distinct;
    std::array<std::string,26> groups;
    for (char c : signs) groups[key[c]-'A'] += c;
    return std::ranges::all_of(groups,[&](auto const& g){ return rotations_fit(g,x,y); });
}

unsigned frequency(std::string const& s, std::string const& word) {
    unsigned hits = 0;
    for (size_t i = s.find(word); i != s.npos; i = s.find(word,i+1)) ++hits;
    return hits;
}

void compare(std::string x, std::string y, std::string core, unsigned letters,
             std::string a, std::string b, mass::Pins pins = {}) {
    mass::Counter count(x,y,core,letters);
    auto signs = Pattern(x+y).distinct;
    mass::Counts direct, rotation;
    auto fill = [&](auto&& self, unsigned index, mass::Pins key) -> void {
        if (index < signs.size()) {
            for (unsigned i = 0; i < letters; ++i) {
                auto next = key;
                if (next.bind(signs[index],'A'+i)) self(self,index+1,next);
            }
            return;
        }
        auto text = decode(y,key);
        mass::Position p{frequency(text,a),frequency(text,b)};
        ++direct[p];
        if (permitted(x,y,key)) ++rotation[p];
    };
    fill(fill,0,pins);
    mass::CountsByStart plain, cycles;
    mass::Appearances(y,a,b).each(pins,[&](mass::Match const& item) {
        plain.record(item,count.direct(item.pin));
        cycles.record(item,count.rotation(item.pin));
    });
    auto matches = [](mass::Counts a, mass::Counts b) {
        std::erase_if(a,[](auto const& x){ return x.second == 0; });
        return a == b;
    };
    assert(matches(mass::exact(plain.selected),direct));
    assert(matches(mass::exact(cycles.selected),rotation));
}
}

int main() {
    std::mt19937 gen(457);
    for (unsigned i = 0; i < 12000; ++i) {
        unsigned n = gen()%8, colors = gen()%9;
        std::vector<mass::Colors> rows(n);
        for (auto& row : rows) row = gen() & ((1u << colors)-1);
        auto expected = brute(rows);
        assert(mass::assignments(rows) == expected);
    }
    compare("p","qrstu", "p",3,"AB","AC");
    compare("prpn","rnyqsy","prny",4,"ABC","AD");
    compare("abac","cdesfs","abcs",4,"AC","BD");
    compare("ef","abcdabcd","abcdef",3,"AB","AC");
    compare("qm","mxpift","qm",4,"AB","CD");
    mass::Pins pins;
    pins.bind('a','A');
    pins.bind('s','D');
    compare("abac","cdesfs","abcs",4,"AC","BD",pins);
}
