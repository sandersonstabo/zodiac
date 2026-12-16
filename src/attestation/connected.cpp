#include "connected.hpp"
#include "dictionary.hpp"
#include <iomanip>
#include <iostream>
#include <sstream>
#include <tuple>

namespace attestation {
struct Grades {
    size_t assignments = 0;
    std::array<std::array<size_t,2>,2*kinds> values{};

    void append(std::array<Rating,2*kinds> const& scores) {
        ++assignments;
        for (size_t i = 0; i < scores.size(); ++i)
            if (scores[i].allowed()) ++values[i][scores[i].edits];
    }

    void emit(std::ostream& out) const {
        out << '\t' << assignments;
        for (auto const& pair : values) out << '\t' << pair[0] << '\t' << pair[1];
        out << '\n';
    }
};

struct Joined {
    std::map<std::tuple<size_t,std::string,bool,int>,Grades> pairs;
    std::map<bool,Grades> sources;
    std::string selected;
};

Joined analyze(std::vector<Connected> const& readings, Dictionary const& dict) {
    Joined result;
    std::ostringstream chosen;
    chosen << std::setprecision(14);
    for (char n = 'A'; n <= 'Z'; ++n) for (char z = 'A'; z <= 'Z'; ++z) for (char k = 'A'; k <= 'Z'; ++k) {
        auto x = readings.front().complete(n,z,k);
        auto simple = std::popcount(letters(x)) == 8;
        Analysis analysis(dict,x);
        std::array<Rating,2*kinds> ratings;
        for (size_t i = 0; i < ratings.size(); ++i) ratings[i] = analysis.best(i/2,i%2);
        result.sources[simple].append(ratings);
        for (size_t i = 0; i < readings.size(); ++i) {
            auto const& r = readings[i];
            auto defects = r.failed(n,z,k);
            auto match = r.links(x);
            result.pairs[{i,match,simple,std::popcount(defects)}].append(ratings);
            if (!ratings[1].allowed() && ratings[5].edits != 0) continue;
            chosen << r.text << '\t' << x << '\t' << match << '\t' << simple << '\t'
                   << (defects ? symbols(defects) : "-");
            for (auto j : {1,3,5}) {
                auto a = ratings[j];
                chosen << '\t' << int(a.edits) << '\t' << a.cost << '\t' << analysis.split(a);
            }
            chosen << '\n';
        }
    }
    result.selected = chosen.str();
    return result;
}

std::vector<std::vector<Connected>> combine(Folder const& table) {
    auto x = read_pattern("z13");
    auto y = read_pattern("z32");
    std::map<std::string,std::vector<Connected>> groups;
    std::ifstream in(table);
    std::string line;
    if (!std::getline(in,line) || !line.starts_with("y\t")) throw std::invalid_argument("Missing Y column");
    std::map<std::string,bool> seen;
    while (std::getline(in,line)) {
        std::string w = line.substr(0,line.find('\t'));
        if (!seen.emplace(w,true).second) continue;
        Connected c(x,y,w);
        groups[c.projection].push_back(std::move(c));
    }
    if (groups.empty() || !in.eof()) throw std::invalid_argument("No complete readings");
    std::vector<std::vector<Connected>> result;
    for (auto& [mask,rows] : groups) result.push_back(std::move(rows));
    return result;
}

void header(std::ostream& out) {
    out << "simple\tassignments";
    for (auto name : vocabularies) for (auto tail : {"","Limited"})
        for (auto v : {"Exact","More"}) out << '\t' << name << tail << v;
    out << '\n';
}

void report(Folder const& input, Folder const& terms, Folder const& table, Folder const& out) {
    std::filesystem::create_directories(out);
    auto dict = compile(input,terms,out);
    auto groups = combine(table);
    std::vector<Joined> data(groups.size());
    #pragma omp parallel for schedule(dynamic)
    for (size_t i = 0; i < groups.size(); ++i) data[i] = analyze(groups[i],dict);
    std::ofstream pairs(out/"pairs.tsv"), sources(out/"patterns.tsv"), selected(out/"selected.tsv");
    pairs << "y\tpattern\tlinks\tfailed\t";
    sources << "pattern\t";
    header(pairs);
    header(sources);
    selected << "y\tx\tlinks\tsimple\tdefects";
    for (auto name : vocabularies) selected << '\t' << name << "Edits\t" << name << "Cost\t" << name << "Words";
    selected << '\n';
    for (size_t i = 0; i < data.size(); ++i) {
        auto const& group = groups[i];
        auto const& mask = group.front().projection;
        for (auto const& [simple,s] : data[i].sources) {
            sources << mask << '\t' << simple;
            s.emit(sources);
        }
        for (auto const& [key,s] : data[i].pairs) {
            auto const& [j,links,simple,failed] = key;
            pairs << group[j].text << '\t' << mask << '\t' << links << '\t' << failed << '\t' << simple;
            s.emit(pairs);
        }
        selected << data[i].selected;
    }
    if (!pairs.flush() || !sources.flush() || !selected.flush()) throw std::runtime_error("Short joined output");
}
}

int main(int argc, char** argv) {
    if (argc != 5) {
        std::cerr << "Expected inputs, vocabulary, readings and output directory\n";
        return 1;
    }
    attestation::report(argv[1],argv[2],argv[3],argv[4]);
}
