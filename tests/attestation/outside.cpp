#include "../../src/attestation/outside.hpp"

#include <cassert>
#include <filesystem>
#include <random>

using namespace attestation;

std::string raw(char const* name) {
    std::ifstream input(std::filesystem::path("data/raw")/name);
    std::string row, s;
    while (input >> row) s += row;
    return s;
}

bool admissible(Outside const& c, std::string const& y, std::array<runs::Alphabet,3> sizes) {
    static auto const xSigns = raw("z13.txt");
    static auto const ySigns = raw("z32.txt");
    if (c.x.substr(0,5+c.extend) != y.substr(25,5+c.extend) || y.substr(8,17) != phrase) return false;
    std::map<char,char> key;
    auto scan = [&](std::string const& signs,std::string const& text) {
        for (size_t i = 0; i < text.size(); ++i)
            if (key.try_emplace(signs[i],text[i]).first->second != text[i]) return false;
        return true;
    };
    if (!scan(xSigns,c.x) || !scan(ySigns,y)) return false;
    for (auto p : {1,2}) {
        auto inventory = sizes[p];
        if (c.expanded) for (auto& n : inventory) n = std::max(runs::Size(1),n);
        for (auto [sign,letter] : key) {
            auto& n = inventory[runs::symbol(letter)];
            if (n == 0) return false;
            --n;
        }
        std::array<std::string,26> used{};
        for (size_t j = 0; j < y.size(); ++j) {
            auto& seen = used[runs::symbol(y[j])];
            auto s = ySigns[j];
            auto size = sizes[p][runs::symbol(y[j])];
            if (size == 0 && c.expanded) size = 1;
            if (seen.size() < size && seen.find(s) != std::string::npos) return false;
            if (seen.size() >= size && seen[seen.size()-size] != s) return false;
            seen += s;
        }
    }
    return true;
}

int main() {
    auto sizes = runs::counts("data/solutions");
    std::mt19937 rng(372);
    for (auto const& c : {Outside{"OUTWERENEFTON",false,false},Outside{"OUTWERENESTON",true,true}}) {
        std::set<std::string> all;
        extensions(c,sizes,[&](auto const& y) {
            assert(all.insert(y).second);
            if (rng()%67==0) assert(admissible(c,y,sizes));
        });
        assert(!all.empty());
        for (auto const& y : all) {
            if (rng()%701) continue;
            for (size_t j : {1,2,3,4,5,6,7,30}) {
                for (char a = 'A'; a <= 'Z'; ++a) {
                    auto test = y;
                    test[j] = a;
                    if (j == 1) test[31] = a;
                    assert(all.contains(test) == admissible(c,test,sizes));
                }
            }
        }
    }
}
