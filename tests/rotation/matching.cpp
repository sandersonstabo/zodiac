#include "../../src/rotation/matching.hpp"
#include "../../src/rotation.hpp"

#include <cassert>

namespace {
bool fits(std::string const& signs, std::string const& text, size_t split) {
    std::array<char,256> lookup{};
    std::array<std::string,26> rows;
    for (size_t i = 0; i < signs.size(); ++i) {
        auto& c = lookup[static_cast<unsigned char>(signs[i])];
        if (c && c != text[i]) return false;
        if (!c) rows[text[i]-'A'] += signs[i];
        c = text[i];
    }
    for (auto const& row : rows)
        if (row.size() > 1 && !rotations_fit(row,signs.substr(0,split),signs.substr(split)))
            return false;
    return true;
}

int brute(std::string const& original, std::string const& text, size_t split) {
    std::string output(original);
    int best = original.size();
    auto search = [&](auto&& go, size_t i, char fresh, int cost) -> void {
        if (cost >= best) return;
        if (i == output.size()) {
            if (fits(output,text,split)) best = cost;
            return;
        }
        for (char c = 'a'; c <= fresh; ++c) {
            output[i] = c;
            go(go,i+1,fresh + int(c==fresh),cost+(original[i]!=c));
        }
    };
    search(search,0,*std::max_element(original.begin(),original.end())+1,0);
    return best;
}

void verify(std::string signs, std::string text, size_t split) {
    misprints::Full model(signs.substr(0,split),signs.substr(split),text.substr(0,split),text.substr(split));
    auto best = model.optimum();
    auto word = model.witness(best);
    assert(model.valid(best,word));
    assert(fits(word,text,split));
    auto result = model.minimum();
    assert(result == brute(signs,text,split));
    assert(result >= model.direct());
}
}

int main() {
    for (int size = 1; size <= 5; ++size) {
        for (int bits = 0; bits < (1 << (2*size-2)); ++bits) {
            std::string signs(size,'a'), text(size,'A');
            for (int j = 1; j < size; ++j) {
                signs[j] += (bits >> (2*j-2)) & 1;
                text[j] += (bits >> (2*j-1)) & 1;
            }
            for (int start = 0; start <= size; ++start) verify(signs,text,start);
        }
    }
    verify("abccda","AAAAAA",3);
    verify("abacab","BAABAB",2);
    verify("abacaba","AABBABC",3);
    verify("bacccba","ABABABA",4);
    auto periodic = misprints::Full("ABC","CDA","AAA","AAA");
    assert(periodic.optimum().row[0].period == 4);
    assert(periodic.minimum() == 0);
    auto long_pair = misprints::Full(std::string(32,'X'),std::string(32,'X'),
                                   std::string(32,'A'),std::string(32,'B'));
    assert(long_pair.minimum() == 32);
}
