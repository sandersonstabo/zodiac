#include "../../src/attestation/combined.hpp"
#include <cassert>
#include <random>
#include <set>

namespace {
using namespace attestation::combined;

void direct(std::string const& x, Pattern const& z, std::string const& y, unsigned width) {
    Case model(x,z,y);
    std::set<std::string> fast;
    model.walk([&](Code word){
        auto text = decode(word);
        unsigned mask = 0;
        for (size_t i = 0; i < 4; ++i) {
            auto a = x.find("AN0K"[i]);
            auto b = z.symbols.find("CLPW"[i]);
            if (b < y.size() && text[a] == y[b]) mask |= 1u<<i;
        }
        assert(model.matches(word) == mask);
        assert(fast.insert(text).second);
    },width);
    std::array<char,128> key{};
    for (size_t i = 0; i < y.size(); ++i) key[z.symbols[i]] = y[i];
    auto place = [&](auto&& recurse, size_t i) -> void {
        if (i < x.size()) {
            char s = x[i];
            if (key[s]) recurse(recurse,i+1);
            else {
                for (unsigned j = 0; j < width; ++j) {
                    key[s] = char('A'+j);
                    recurse(recurse,i+1);
                }
                key[s] = 0;
            }
            return;
        }
        std::array<std::string,26> groups;
        for (char c = '!'; c <= '~'; ++c) if (key[c]) groups[key[c]-'A'] += c;
        for (auto const& g : groups) if (!rotations_fit(g,x,z.symbols)) return;
        std::string text;
        for (char s : x) text += key[s];
        assert(fast.erase(text) == 1);
    };
    place(place,0);
    assert(fast.empty());
}
}

int main() {
    auto x = read_pattern("z13").symbols;
    auto y = read_pattern("z32").symbols;
    std::mt19937 rng(3360);
    for (size_t j = 0; j < y.size(); ++j) {
        Pattern z(std::string(y).erase(j,1));
        int used = 0;
        for (int n = 0; n < 1200 && used < 6; ++n) {
            std::string text;
            std::array<std::string,26> groups;
            std::array<char,128> key{};
            for (char s : z.distinct) {
                key[s] = 'A'+rng()%22;
                groups[key[s]-'A'] += s;
            }
            if (std::ranges::any_of(groups,[&](auto const& g){return !rotations_fit(g,x,z.symbols);})) continue;
            for (char s : z.symbols) text += key[s];
            direct(x,z,text,5);
            ++used;
        }
        assert(used > 0);
    }
}
