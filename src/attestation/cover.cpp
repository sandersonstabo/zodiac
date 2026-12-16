#include "cover.hpp"
#include "../spacing/lexicon.hpp"
#include <filesystem>
#include <iomanip>
#include <iostream>
#include <map>
#include <sstream>
#include <tuple>

namespace attestation {
using Folder = std::filesystem::path;

Dictionary compile(Folder const& input, Folder const& terms, Folder const& out) {
    auto books = spacing::training(input);
    std::ifstream counts(terms);
    std::string token, last;
    using Count = uint64_t;
    Count brown, early, rawA = 0, rawB = 0, totalA = 0, totalB = 0;
    std::map<std::string,std::pair<Count,Count>> eligible;
    while (counts >> token) {
        if (last >= token || !std::ranges::all_of(token,spacing::capital) || !(counts >> brown >> early) || (!early && !brown))
            throw std::invalid_argument("Bad counts");
        last = token;
        rawA += early;
        rawB += brown;
        if (token.size() == 1 && token != "I" && token != "A") continue;
        if (books[token] < 5) brown = 0;
        if (!early && !brown) continue;
        eligible[token] = {early,brown};
        totalA += early;
        totalB += brown;
    }
    if (!counts.eof() || rawA != 1900 || rawB != 804289 || !totalA || !totalB)
        throw std::invalid_argument("Incomplete training sample");
    std::array<size_t,kinds> sizes{};
    Dictionary lexicon;
    for (auto const& [word,pair] : eligible) {
        auto [a,b] = pair;
        sizes[0] += a != 0;
        sizes[1] += b != 0;
        ++sizes[2];
        if (word.size() > 14) continue;
        double u = double(a)/totalA, v = double(b)/totalB;
        Prices costs{a ? -std::log(u) : infinity,b ? -std::log(v) : infinity,-std::log((u+v)/2)};
        lexicon.add(word,costs);
    }
    std::ofstream log(out/"vocabulary.tsv");
    log << "group\ttypes\ttokens\n" << "early\t" << sizes[0] << '\t' << totalA << '\n'
        << "english\t" << sizes[1] << '\t' << totalB << '\n' << "union\t" << sizes[2] << "\t-\n";
    if (!log.flush()) throw std::runtime_error("No vocabulary output");
    return lexicon;
}

struct Example {
    double cost;
    std::string x;
    std::string best;
    auto operator<=>(Example const&) const = default;
};

struct Ranking {
    uint64_t count = 0;
    std::vector<Example> examples;
    static constexpr size_t maximum = 8;

    void keep(Example e) {
        examples.insert(std::lower_bound(examples.begin(),examples.end(),e),std::move(e));
        if (examples.size() > maximum) examples.pop_back();
    }

    void add(std::string const& x, Analysis const& a, Rating r) {
        ++count;
        if (r.allowed() && (examples.size() < maximum || r.cost <= examples.back().cost))
            keep({r.cost,x,a.split(r)});
    }

    void combine(Ranking const& other) {
        count += other.count;
        for (auto const& e : other.examples) keep(e);
    }
};

using Row = std::array<Ranking,3>;
struct Table {
    std::array<Row,rules.size()*kinds*2*9> values{};

    Row& at(size_t i, size_t k, size_t limit, size_t options) {
        return values[(((i*kinds+k)*2+limit)*9+options)];
    }

    void consider(std::string const& x, Dictionary const& dict) {
        Analysis a(dict,x);
        std::array<std::array<Rating,2>,kinds> ratings;
        for (size_t k = 0; k < kinds; ++k)
            for (size_t t = 0; t < 2; ++t) ratings[k][t] = a.best(k,t);
        for (size_t i = 0; i < rules.size(); ++i)
            if (auto options = rules[i].accept(x))
                for (size_t k = 0; k < kinds; ++k)
                    for (size_t t = 0; t < 2; ++t) {
                        auto r = ratings[k][t];
                        at(i,k,t,std::popcount(options))[r.edits].add(x,a,r);
                    }
    }

    void combine(Table const& other) {
        for (size_t j = 0; j < values.size(); ++j)
            for (size_t e = 0; e < 3; ++e) values[j][e].combine(other.values[j][e]);
    }

    void write(Folder const& out) {
        std::ofstream summary(out/"coverage.tsv"), entries(out/"ranked.tsv");
        std::string header = "form\tpad\twidth\tlexicon\trestricted\tchoices";
        summary << header << "\texact\tedited\tmissed\n";
        entries << header << "\tedits\trank\tx\toptions\twords\tcost\n" << std::setprecision(15);
        for (size_t i = 0; i < rules.size(); ++i) {
            auto rule = rules[i];
            for (size_t k = 0; k < kinds; ++k) for (size_t t = 0; t < 2; ++t)
                for (size_t n = 1; n <= 8; ++n) {
                    auto& row = at(i,k,t,n);
                    if (!row[0].count && !row[1].count && !row[2].count) continue;
                    std::ostringstream prefix;
                    prefix << label(rule.form) << '\t' << rule.expanded << '\t' << 5+rule.extend << '\t'
                        << vocabularies[k] << '\t' << t << '\t' << n;
                    summary << prefix.str();
                    for (auto const& r : row) summary << '\t' << r.count;
                    summary << '\n';
                    for (size_t e = 0; e < 2; ++e) {
                        size_t rank = 0;
                        for (auto const& x : row[e].examples)
                            entries << prefix.str() << '\t' << e << '\t' << ++rank << '\t' << x.x << '\t'
                                << symbols(rule.accept(x.x)) << '\t' << x.best << '\t' << x.cost << '\n';
                    }
                }
        }
        if (!summary.flush() || !entries.flush()) throw std::runtime_error("Incomplete results");
    }
};

void controls(Folder const& out, Dictionary const& dict) {
    std::ifstream source(out/"controls.tsv");
    std::ofstream log(out/"passages.tsv");
    std::string header,group,x;
    std::getline(source,header);
    if (header != "group\tposition\twhole\tchanged\tx") throw std::invalid_argument("Unknown control format");
    log << header << "\tlexicon\trestricted\tedits\twords\tcost\n" << std::setprecision(15);
    size_t pos, whole, changed, rows = 0;
    while (source >> group >> pos >> whole >> changed >> x) {
        if (x.size() != 13 || whole > 1 || changed > 1) throw std::invalid_argument("Bad window");
        ++rows;
        Analysis a(dict,x);
        for (size_t k = 0; k < kinds; ++k)
            for (size_t t = 0; t < 2; ++t) {
                auto r = a.best(k,t);
                log << group << '\t' << pos << '\t' << whole << '\t' << changed << '\t' << x
                    << '\t' << vocabularies[k] << '\t' << t << '\t' << unsigned(r.edits)
                    << '\t' << a.split(r) << '\t';
                if (r.allowed()) log << r.cost;
                else log << '-';
                log << '\n';
            }
    }
    if (rows != 706 || !source.eof() || !log.flush()) throw std::runtime_error("Incomplete controls");
}

void study(Dictionary const& dict, Folder const& out) {
    controls(out,dict);
    Table total;
    std::vector<std::string> strings;
    strings.reserve(2300000);
    for (auto p : {Phrase::Single,Phrase::Double})
        readings(p,[&](std::string const& x) { strings.push_back(x); });
    #pragma omp parallel
    {
        Table local;
        #pragma omp for schedule(dynamic,1024)
        for (size_t i = 0; i < strings.size(); ++i) local.consider(strings[i],dict);
        #pragma omp critical
        total.combine(local);
    }
    total.write(out);
}
}

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    auto dict = attestation::compile(argv[1],argv[2],argv[3]);
    attestation::study(dict,argv[3]);
}
