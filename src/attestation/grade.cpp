#include "dictionary.hpp"
#include <iomanip>
#include <iostream>
#include <set>
#include <sstream>

namespace attestation {
std::vector<std::string> corpus(Folder const& table) {
    std::ifstream in(table);
    std::string line,field;
    if (!std::getline(in,line)) throw std::invalid_argument("Missing header");
    std::istringstream header(line);
    size_t index = 0;
    while (std::getline(header,field,'\t') && field != "x") ++index;
    if (field != "x") throw std::invalid_argument("Expected an x column");
    std::set<std::string> xs;
    while (std::getline(in,line)) {
        std::istringstream row(line);
        for (size_t i = 0; i <= index; ++i)
            if (!std::getline(row,field,'\t')) throw std::invalid_argument("Short row");
        if (field.size() != 13 || !std::ranges::all_of(field,[](char c){return 'A' <= c && c <= 'Z';}))
            throw std::invalid_argument("Malformed X");
        xs.insert(field);
    }
    if (!in.eof() || xs.empty()) throw std::invalid_argument("Incomplete table");
    return {xs.begin(),xs.end()};
}

void grade(Folder const& input, Folder const& terms, Folder const& table, Folder const& out) {
    auto xs = corpus(table);
    std::filesystem::create_directories(out);
    auto dict = compile(input,terms,out);
    std::vector<std::string> rows(xs.size());
    #pragma omp parallel for schedule(dynamic,128)
    for (size_t i = 0; i < xs.size(); ++i) {
        Analysis analysis(dict,xs[i]);
        std::ostringstream row;
        row << std::setprecision(14) << xs[i];
        for (size_t k = 0; k < kinds; ++k) for (bool limit : {false,true}) {
            auto r = analysis.best(k,limit);
            if (r.allowed()) row << '\t' << int(r.edits) << '\t' << r.cost << '\t' << analysis.split(r);
            else row << "\t2\t-\t-";
        }
        row << '\n';
        rows[i] = std::move(row).str();
    }
    std::ofstream result(out/"grades.tsv");
    result << 'x';
    for (auto kind : vocabularies) for (auto tail : {"","Limited"})
        for (auto item : {"Edits","Cost","Words"}) result << '\t' << kind << tail << item;
    result << '\n';
    for (auto const& row : rows) result << row;
    if (!result.flush()) throw std::runtime_error("Incomplete vocabulary report");
}
}

int main(int argc, char** argv) {
    if (argc != 5) {
        std::cerr << "Expected inputs, vocabulary, readings and output directory\n";
        return 1;
    }
    attestation::grade(argv[1],argv[2],argv[3],argv[4]);
}
