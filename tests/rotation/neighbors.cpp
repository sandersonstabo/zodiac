#include "../../src/rotation/neighbors.hpp"

#include <cassert>
#include <set>
#ifdef _OPENMP
#include <omp.h>
#endif

namespace {

using namespace misprints;

bool accepts(std::string const& z, std::string const& text, size_t split) {
    for (char letter : {'A','B'}) {
        std::string letters;
        for (size_t i = 0; i < text.size(); ++i)
            if (text[i] == letter && letters.find(z[i]) == std::string::npos)
                letters += z[i];
        if (letters.empty()) continue;
        std::string left, right;
        for (size_t i = 0; i < z.size(); ++i) {
            if (letters.find(z[i]) == std::string::npos) continue;
            if (text[i] != '.' && text[i] != letter) return false;
            (i < split ? left : right) += z[i];
        }
        std::ranges::sort(letters);
        bool valid = false;
        do {
            std::string copies = letters;
            while (copies.size() < z.size()+letters.size()) copies += letters;
            if (copies.find(left) != std::string::npos && copies.find(right) != std::string::npos) {
                valid = true;
                break;
            }
        } while (std::next_permutation(letters.begin()+1,letters.end()));
        if (!valid) return false;
    }
    return true;
}

std::set<std::string> all(size_t n, std::string_view alphabet) {
    if (!n) return {""};
    std::set<std::string> words;
    for (auto const& word : all(n-1,alphabet))
        for (char c : alphabet) words.insert(word+c);
    return words;
}

void verify(std::string const& z, std::string const& text, size_t split, Hit const& found) {
    bool exact = accepts(z,text,split);
    assert(found.exact == exact);
    bool spelling = exact;
    unsigned left = 0, right = 0, fresh = 0;
    edits::Bits changed = 0, old = 0;
    for (size_t i = 0; i < z.size() && !exact; ++i) {
        std::string erased = text;
        erased[i] = '.';
        spelling |= accepts(z,erased,split);
        auto replaced = z;
        std::set<char> alternatives(z.begin(),z.end());
        alternatives.insert('!');
        alternatives.erase(z[i]);
        for (auto c : alternatives) {
            replaced[i] = c;
            if (!accepts(replaced,text,split)) continue;
            changed |= edits::single(i);
            if (c == '!') ++fresh;
            else old |= edits::single(i);
            if (i < split) ++left;
            else ++right;
        }
    }
    assert(found.spelling == spelling);
    assert(found.at == changed && found.existing == old);
    assert(found.left == left && found.right == right && found.fresh == fresh);
}

void check(size_t length, size_t split, std::string_view alphabet) {
    using Catalog = std::map<std::string,std::set<std::string>>;
    auto left = all(split,"AB.");
    auto right = all(length-split,"AB.");
    auto first = fixed(Catalog{{"left",left}},0,split);
    auto second = fixed(Catalog{{"right",right}},split,length-split);
    for (auto const& z : all(length,alphabet)) {
        auto result = analyze(z.substr(0,split),z.substr(split),first,second);
        unsigned i = 0;
        for (auto const& x : left) {
            unsigned j = 0;
            for (auto const& y : right)
                verify(z,x+y,split,result[{i,j++}]);
            ++i;
        }
    }
}

}

int main() {
#ifdef _OPENMP
    omp_set_num_threads(2);
#endif
    for (size_t n = 1; n <= 5; ++n)
        for (size_t split = 0; split <= n; ++split)
            check(n,split,n <= 4 ? "123" : "12");
}
