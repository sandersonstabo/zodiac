#include "rotation/recognition.hpp"
#include "rotation/neighbors.hpp"

#include <fstream>
#include <iostream>

namespace {

void calibrate() {
    std::cout << "source\tkind\ti\tj\tedits\tdirect\tspell\tsigns\tchanged\textra\t"
                 "direct_a\tspell_a\tsigns_a\tchanged_a\textra_a\n";
    for (std::string code : {"z408","z340","z340_printed"}) {
        auto samples = edits::samples(code,2000);
        std::vector<std::string> rows(samples.size());
        #pragma omp parallel for schedule(dynamic)
        for (size_t i = 0; i < samples.size(); ++i) rows[i] = misprints::recognize(samples[i]);
        for (auto const& row : rows) std::cout << row;
    }
}

void columns(misprints::Tally v) {
    std::cout << '\t' << v.exact << '\t' << v.spell << '\t' << v.signs << '\t' << v.either
              << '\t' << v.observed << '\t' << v.x << '\t' << v.y << '\t' << v.shared;
}

std::string names(misprints::Pool const& pool, unsigned row) {
    std::string result;
    for (auto i : pool.entries[row].pools) {
        if (!result.empty()) result += ',';
        result += pool.labels[i];
    }
    return result;
}

void screen(std::string directory, std::ostream& detail) {
    auto subjects = history::short_sets(directory);
    subjects["mascot"] = {"ALFREDENEUMAN"};
    history::Catalog plans{
        {"suffix",clues::suffix("INCHES",false)},
        {"both",clues::anchors("RADIANS","INCHES",false)},
        {"both_end",clues::anchors("RADIANS","INCHES",true)},
        {"reverse",clues::anchors("INCHES","RADIANS",false)},
        {"published",history::select(directory+"/direct.tsv",1,32,0)}
    };
    for (auto const& [label,pool] : clues::language()) plans["phrases_"+label] = pool;
    auto x = read_pattern("z13").symbols;
    auto y = read_pattern("z32").symbols;
    auto a = misprints::fixed(subjects,0,x.size());
    auto b = misprints::fixed(plans,x.size(),y.size());
    auto hits = misprints::analyze(x,y,a,b);
    std::vector<misprints::Result> totals(a.labels.size()*b.labels.size());
    detail << "xid\tyid\tpools\tplans\texact\tspelling\tleft\tright\tfresh\tpositions\texisting\n";
    for (auto const& [pair,h] : hits) {
        auto [i,j] = pair;
        detail << i+1 << '\t' << j+1 << '\t' << names(a,i) << '\t' << names(b,j)
               << '\t' << h.exact << '\t' << h.spelling << '\t' << h.left << '\t' << h.right
               << '\t' << h.fresh << '\t' << h.at << '\t' << h.existing << '\n';
        for (auto l : a.entries[i].pools)
            for (auto r : b.entries[j].pools)
                totals[l*b.labels.size()+r].include(pair,h);
    }
    std::cout << "pool\tplan\tnshort\tnlong";
    for (std::string kind : {"pairs","short","long"})
        for (std::string count : {"exact","spelling","sign","either","existing","x","y","intersect"})
            std::cout << '\t' << kind << '_' << count;
    std::cout << '\n';
    for (unsigned i = 0; i < a.labels.size(); ++i)
        for (unsigned j = 0; j < b.labels.size(); ++j) {
            auto const& entry = totals[i*b.labels.size()+j];
            std::cout << a.labels[i] << '\t' << b.labels[j] << '\t' << a.sizes[i] << '\t' << b.sizes[j];
            columns(entry.pairs);
            columns(misprints::Result::distinct(entry.left));
            columns(misprints::Result::distinct(entry.right));
            std::cout << '\n';
        }
}

}

int main(int argc, char** argv) {
    if (argc == 2 && std::string_view(argv[1]) == "--calibration") {
        calibrate();
        return 0;
    }
    if (argc != 3) return 1;
    std::ofstream output(argv[2]);
    if (!output) return 2;
    screen(argv[1],output);
    output.close();
    return output && std::cout ? 0 : 3;
}
