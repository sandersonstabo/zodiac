#include "twins.hpp"
#include "../reading.hpp"
#include <filesystem>
#include <iostream>

namespace attestation::diagnosis {
bool target(std::string_view z) {
    return z[0] == z[25] && z[1] == z[31] && z[5] == z[13];
}

void evaluate(std::ostream& pairs, std::ostream& runs, std::string_view name, std::string_view text, Key const& key) {
    std::vector<size_t> starts;
    for (size_t j = 0; j+31 <= text.size(); ++j) {
        Pattern p(text.substr(j,31));
        if (p.distinct.size() == 29 && p.equalities[0].first != p.equalities[1].first) starts.push_back(j);
    }
    for (size_t i = 0; i+13 <= text.size(); ++i) {
        auto x = text.substr(i,13);
        auto letters = Pattern(x).distinct;
        for (size_t j : starts) {
            if (i+13 > j && j+31 > i) continue;
            auto y = text.substr(j,31);
            int common = 0, single = 0;
            for (char c : letters) if (y.find(c) != y.npos) {
                ++common;
                single += y.find(c) == y.rfind(c);
            }
            if (common != 5 || single != 5) continue;
            std::string errors;
            for (char c = 'A'; c <= 'Z'; ++c)
                if (!Column{pick(key,x,c),pick(key,y,c)}.holds()) errors.push_back(c);
            pairs << name << '\t' << i+1 << '\t' << j+1 << '\t' << letters.size() << '\t'
                  << (errors.empty() ? "-" : errors) << '\n';
            if (!errors.empty()) continue;
            std::array<std::array<Recovery,5>,2> records{};
            duplicate(key,x,y,[&](Duplicate const& r, std::string_view z) {
                auto& selection = records[r.shared];
                selection[0].count(r);
                if (r.second-r.first > 1) selection[1].count(r);
                if (r.second-r.first == 8) selection[2].count(r);
                if (r.first == 5 && r.second == 13) {
                    selection[3].count(r);
                    if (target(z)) selection[4].count(r);
                }
            });
            if (records[0][0].total+records[1][0].total != 22*31) throw std::logic_error("Wrong damage count");
            constexpr std::array<std::string_view,5> groups{"all","separate","gap8","pair","exact"};
            for (size_t k = 0; k < groups.size(); ++k) for (size_t shared = 0; shared < 2; ++shared) {
                runs << name << '\t' << i+1 << '\t' << j+1 << '\t' << groups[k] << '\t' << shared;
                records[shared][k].emit(runs);
                runs << '\n';
            }
        }
    }
}

void study(std::filesystem::path const& path) {
    std::filesystem::create_directories(path);
    std::ofstream pairs(path/"pairs.tsv"), runs(path/"insertions.tsv");
    pairs << "source\tx\ty\tnx\terrors\n";
    runs << "source\tx\ty\tgroup\tshared\ttotal\tvisible\tunique\tposition\tboth\tonly\tidentical"
            "\ttied\tonlyIdentical\tleft\tright\tfirstIdentical\n";
    for (std::string code : {"z408","z340"}) {
        auto raw = read_pattern(code).symbols;
        if (code == "z408") raw.resize(390);
        Solution source(code);
        Key key{};
        for (char c : raw) key[c] = source.assignment(c);
        evaluate(pairs,runs,code,in_order(raw,reading_order(code)),key);
        if (code == "z340") evaluate(pairs,runs,"printed",raw,key);
    }
    if (!pairs.flush() || !runs.flush()) throw std::runtime_error("Missing results");
}
}

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "Expected output directory\n";
        return 1;
    }
    attestation::diagnosis::study(argv[1]);
}
