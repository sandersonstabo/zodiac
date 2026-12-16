#include "../../src/attestation/connected.hpp"
#include <cassert>
#include <random>

namespace {
using namespace attestation;

void verify(Pattern const& x, Pattern const& y, std::string const& text, char n, char z, char k) {
    Connected p(x,y,text);
    auto shortText = p.complete(n,z,k);
    std::array<char,256> key{};
    auto add = [&](std::string const& symbols, std::string const& words) {
        assert(symbols.size() == words.size());
        for (size_t i = 0; i < words.size(); ++i) {
            auto& c = key[symbols[i]];
            assert(!c || c == words[i]);
            c = words[i];
        }
    };
    add(y.symbols,text);
    add(x.symbols,shortText);
    assert(key['N'] == n && key['0'] == z && key['K'] == k);
    Mask broken = 0;
    for (char c = 'A'; c <= 'Z'; ++c) {
        std::string group;
        for (size_t s = 0; s < key.size(); ++s) if (key[s] == c) group += char(s);
        if (!rotations_fit(group,x.symbols,y.symbols)) broken |= letter(c);
    }
    assert(broken == p.failed(n,z,k));
    std::string expected;
    for (char c : std::string_view("CLPW")) {
        auto i = y.symbols.rfind(c);
        if (shortText[i-25] == text[i]) expected += c;
    }
    assert(p.links(shortText) == (expected.empty() ? "-" : expected));
}
}

int main() {
    auto x = read_pattern("z13"), y = read_pattern("z32");
    std::mt19937 rng(2631712);
    for (int a = 1; a <= 26; ++a) {
        auto draw = [&]() { return char('A'+rng()%a); };
        for (size_t i = 0; i < 18; ++i) {
            std::array<char,256> key{};
            for (char s : y.distinct) key[s] = draw();
            std::string text;
            for (char s : y.symbols) text += key[s];
            char n = draw(), z = draw(), k = draw();
            verify(x,y,text,n,z,k);
            verify(x,y,text,n,n,n);
            verify(x,y,text,key['L'],key['P'],key['W']);
        }
    }
}
