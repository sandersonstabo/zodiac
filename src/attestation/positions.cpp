#include "positions.hpp"
#include <filesystem>
#include <fstream>
#include <iostream>
#include <set>

namespace attestation::positions {
using Path = std::filesystem::path;
inline constexpr std::array<std::string_view,5> groups{"all","permutations","capitals","spacings","actual"};
inline constexpr std::array<std::string_view,3> scores{"two","full","simple"};

struct Counts {
    std::array<std::array<std::array<uint32_t,33>,3>,5> freq{};
    std::array<std::array<std::array<uint32_t,32>,3>,5> byText{};

    void add(int g, Choices v) {
        std::array<Set,3> mask{v.looser,v.rotation,v.simple};
        for (int j = 0; j < 3; ++j) {
            ++freq[g][j][std::popcount(mask[j])];
            for (Set b = mask[j]; b; b &= b-1)
                ++byText[g][j][std::countr_zero(b)];
        }
    }

    void write(Path const& path, Tables const& model) const {
        std::ofstream layout(path/"positions.tsv"), entries(path/"carriers.tsv");
        layout << "group\ttest\treadings\tassignments\n";
        entries << "group\ttest\ty\tassignments\n";
        for (size_t g = 0; g < groups.size(); ++g)
            for (size_t j = 0; j < scores.size(); ++j) {
                for (size_t i = 0; i < freq[g][j].size(); ++i) if (freq[g][j][i])
                    layout << groups[g] << '\t' << scores[j] << '\t' << i << '\t' << freq[g][j][i] << '\n';
                for (size_t i = 0; i < model.readings.size(); ++i)
                    entries << groups[g] << '\t' << scores[j] << '\t' << model.readings[i] << '\t'
                            << byText[g][j][i] << '\n';
            }
        if (!layout.flush() || !entries.flush()) throw std::runtime_error("Incomplete position tables");
    }
};

void scan(Path const& table, Path const& out) {
    std::filesystem::create_directories(out);
    std::ifstream in(table);
    std::string line;
    if (!std::getline(in,line) || !line.starts_with("y\t")) throw std::invalid_argument("Missing Y column");
    Tables model;
    std::set<std::string> seen;
    while (std::getline(in,line)) {
        auto w = line.substr(0,line.find('\t'));
        if (seen.insert(w).second) model.add(w);
    }
    if (!in.eof() || seen.empty()) throw std::invalid_argument("Invalid word list");
    auto slots = singleton();
    std::array<bool,32> fixed{};
    for (int i : actual) fixed[i] = true;
    Counts totals;
    for (int a : slots) for (int e : slots) if (a != e)
    for (int m : slots) if (m != a && m != e)
    for (int h : slots) if (h != a && h != e && h != m)
    for (int z : slots) if (z != a && z != e && z != m && z != h) {
        Sites key{a,e,m,h,z};
        auto v = model.classify(key);
        totals.add(0,v);
        if (fixed[a] && fixed[e] && fixed[m] && fixed[h] && fixed[z]) totals.add(1,v);
        if (h == actual[3] && z == actual[4] &&
            uppercase(signs[a]) && uppercase(signs[e]) && uppercase(signs[m])) {
            totals.add(2,v);
            if (m == a+1 && z == e+2) totals.add(3,v);
        }
        if (key == actual) totals.add(4,v);
    }
    totals.write(out,model);
}
}

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "Expected readings table and output directory\n";
        return 1;
    }
    attestation::positions::scan(argv[1],argv[2]);
}
