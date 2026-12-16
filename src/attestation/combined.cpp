#include "combined.hpp"
#include "dictionary.hpp"
#include <iomanip>
#include <iostream>
#include <tuple>

namespace attestation::combined {
constexpr size_t scales = 2*kinds;
using Marks = std::array<uint8_t,scales>;

struct Totals {
    size_t count = 0;
    std::array<std::array<size_t,2>,scales> hits{};

    void add(Marks const& values) {
        ++count;
        for (size_t j = 0; j < scales; ++j)
            if (values[j] < 2) ++hits[j][values[j]];
    }

    void emit(std::ostream& out) const {
        out << '\t' << count;
        for (auto const& s : hits) out << '\t' << s[0] << '\t' << s[1];
        out << '\n';
    }
};

std::vector<Case> load(Folder const& path) {
    auto x = read_pattern("z13").symbols;
    auto y = read_pattern("z32").symbols;
    std::ifstream rows(path);
    std::string line;
    if (!std::getline(rows,line) || !line.starts_with("id\tsite\tsigns\ty\t"))
        throw std::invalid_argument("Missing cases");
    std::vector<Case> cases;
    while (std::getline(rows,line)) {
        unsigned id, site;
        std::string z,text;
        std::istringstream in(line);
        if (!(in >> id >> site >> z >> text) || id != cases.size()+1 || id > 65535 ||
            site < 1 || site > y.size() || std::string(y).erase(site-1,1) != z)
            throw std::invalid_argument("Invalid row");
        cases.emplace_back(x,Pattern(z),text);
    }
    if (cases.empty() || !rows.eof()) throw std::invalid_argument("Incomplete cases");
    return cases;
}

std::string symbols(unsigned mask) {
    std::string s;
    for (int j = 0; j < 4; ++j) if (mask & (1u<<j)) s += "CLPW"[j];
    return s.empty() ? "-" : s;
}

void assess(Folder const& input, Folder const& terms, Folder const& table, Folder const& out) {
    auto cases = load(table);
    std::filesystem::create_directories(out);
    auto dict = compile(input,terms,out);
    std::vector<Code> records;
    for (size_t i = 0; i < cases.size(); ++i)
        cases[i].walk([&](Code word){records.push_back((word<<16)+i);});
    std::ranges::sort(records);
    std::vector<size_t> starts;
    for (size_t i = 0; i < records.size(); ++i) {
        if (i && records[i] == records[i-1]) throw std::logic_error("Duplicate assignment");
        if (i == 0 || (records[i]>>16) != (records[i-1]>>16)) starts.push_back(i);
    }
    auto size = starts.size();
    starts.push_back(records.size());
    std::cerr << size << " distinct X, " << records.size() << " pairs\n";
    std::vector<Marks> scores(size);
    std::vector<std::string> selected(size);
    #pragma omp parallel for schedule(dynamic,96)
    for (size_t i = 0; i < size; ++i) {
        auto x = decode(records[starts[i]]>>16);
        Analysis analysis(dict,x);
        std::array<Rating,scales> ratings;
        for (size_t j = 0; j < scales; ++j) {
            ratings[j] = analysis.best(j/2,j%2);
            scores[i][j] = ratings[j].edits;
        }
        if (scores[i][0] == 2 && scores[i][4] != 0 && scores[i][5] == 2) continue;
        std::ostringstream row;
        row << std::setprecision(14) << x << '\t' << std::popcount(letters(x)) << '\t';
        for (size_t k = starts[i]; k < starts[i+1]; ++k) {
            if (k != starts[i]) row << ',';
            row << (records[k]&65535)+1;
        }
        for (auto const& r : ratings) {
            if (r.allowed()) row << '\t' << int(r.edits) << '\t' << r.cost << '\t' << analysis.split(r);
            else row << "\t2\t-\t-";
        }
        row << '\n';
        selected[i] = std::move(row).str();
    }
    std::ofstream counts(out/"counts.tsv"), best(out/"selected.tsv");
    counts << "id\tlinks\tsimple\tassignments";
    best << "x\tdistinct\tcases";
    for (auto name : vocabularies) for (auto tail : {"","Limited"}) {
        for (auto field : {"Exact","More"}) counts << '\t' << name << tail << field;
        for (auto field : {"Edits","Cost","Words"}) best << '\t' << name << tail << field;
    }
    counts << '\n';
    best << '\n';
    std::map<std::tuple<int,unsigned,bool>,Totals> total;
    for (size_t i = 0; i < size; ++i) {
        auto code = records[starts[i]]>>16;
        bool simple = std::popcount(letters(decode(code))) == 8;
        total[{0,0,simple}].add(scores[i]);
        for (size_t k = starts[i]; k < starts[i+1]; ++k) {
            size_t j = records[k]&65535;
            total[{j+1,cases[j].matches(code),simple}].add(scores[i]);
        }
        best << selected[i];
    }
    for (auto const& [index,t] : total) {
        auto [id,mask,simple] = index;
        counts << id << '\t' << symbols(mask) << '\t' << simple;
        t.emit(counts);
    }
    if (!counts.flush() || !best.flush()) throw std::runtime_error("Incomplete joint scores");
}
}

int main(int argc, char** argv) {
    if (argc != 5) {
        std::cerr << "Expected inputs, vocabulary, cases and output directory\n";
        return 1;
    }
    attestation::combined::assess(argv[1],argv[2],argv[3],argv[4]);
}
