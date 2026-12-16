#include "dictionary.hpp"
#include "outside.hpp"
#include <iomanip>
#include <sstream>

namespace attestation {
struct Side {
    Rating best;
    std::string words;
};

using Splits = std::array<std::array<Side,2>,kinds>;

Splits resolve(Dictionary const& dict, std::string_view v) {
    Analysis a(dict,v);
    Splits r;
    for (size_t k = 0; k < kinds; ++k)
        for (size_t t = 0; t < 2; ++t) {
            auto result = a.best(k,t);
            r[k][t] = {result,a.split(result)};
        }
    return r;
}

struct Group {
    uint64_t total = 0;
    Mask options = 0;
    std::string y;
    std::string left;
    std::string right;
    double cost = infinity;

    void add(std::string const& s, Side const& l, Side const& r) {
        ++total;
        options |= letter(s[1]);
        auto value = (l.best.allowed() ? l.best.cost : 0) + (r.best.allowed() ? r.best.cost : 0);
        if (value < cost || (value == cost && s < y)) {
            cost = value;
            y = s;
            left = l.words;
            right = r.words;
        }
    }
};

using Both = std::array<std::array<std::array<std::array<Group,3>,3>,2>,kinds>;

std::string results(Outside const& test, Dictionary const& dict, std::array<runs::Alphabet,3> const& sizes) {
    std::map<std::string,Splits> suffixes;
    Both bins;
    std::string prefix;
    Splits starts;
    extensions(test,sizes,[&](std::string const& y) {
        if (y.compare(0,8,prefix) != 0) {
            prefix = y.substr(0,8);
            starts = resolve(dict,prefix);
        }
        auto [position,inserted] = suffixes.try_emplace(y.substr(25));
        auto& ends = position->second;
        if (inserted) ends = resolve(dict,position->first);
        for (size_t k = 0; k < kinds; ++k)
            for (size_t t = 0; t < 2; ++t) {
                auto const& l = starts[k][t];
                auto const& r = ends[k][t];
                bins[k][t][l.best.edits][r.best.edits].add(y,l,r);
            }
    });
    std::ostringstream output;
    output << std::setprecision(15);
    for (size_t k = 0; k < kinds; ++k)
        for (size_t t = 0; t < 2; ++t)
            for (size_t l = 0; l < 3; ++l)
                for (size_t r = 0; r < 3; ++r) {
                    auto& bin = bins[k][t][l][r];
                    if (!bin.total) continue;
                    output << test.x << '\t' << test.expanded << '\t' << 5+test.extend
                        << '\t' << vocabularies[k] << '\t' << t << '\t' << l << '\t' << r
                        << '\t' << bin.total << '\t' << symbols(bin.options) << '\t' << bin.y
                        << '\t' << bin.left << '\t' << bin.right << '\t';
                    if (l == 2 || r == 2) output << '-';
                    else output << bin.cost;
                    output << '\n';
                }
    return output.str();
}

void assess(Folder const& data, Folder const& input, Folder const& terms, Folder const& out) {
    auto dict = compile(input,terms,out);
    auto sizes = runs::counts(data/"solutions");
    std::vector<Outside> cases;
    for (std::string x : {"OUTWERENEFTON","OUTWERENESTON"})
        for (bool expanded : {false,true})
            for (bool extend : {false,true}) cases.push_back({x,expanded,extend});
    std::vector<std::string> rows(cases.size());
    #pragma omp parallel for schedule(dynamic)
    for (size_t j = 0; j < cases.size(); ++j) rows[j] = results(cases[j],dict,sizes);
    std::ofstream output(out/"outside.tsv");
    output << "x\tpad\twidth\tlexicon\trestricted\tleft\tright\tcount\tseconds\ty\tstart\tend\tcost\n";
    for (auto const& lines : rows) output << lines;
    if (!output.flush()) throw std::runtime_error("Incomplete table");
}
}

int main(int argc, char** argv) {
    if (argc != 5) return 2;
    attestation::assess(argv[1],argv[2],argv[3],argv[4]);
}
