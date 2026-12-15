#include "language.hpp"
#include "../language.hpp"
#include <iomanip>
#include <iostream>

namespace {
using namespace mass;

void rank(std::ostream& out, Family const& family, std::string const& model, language::Path const& table) {
    exhaustive::Costs cost(table);
    for (auto prefix : {"","MEIS"}) {
        for (unsigned i = 0; i < family.orders.size(); ++i) {
            long double total = 0;
            std::pair<uint32_t,std::string> best{UINT32_MAX,{}};
            unsigned winners = 0;
            for (auto const& word : family.base) {
                auto text = family.rename(word,i);
                uint32_t score = cost.score(text,prefix);
                total += std::exp(-static_cast<long double>(score)/4096);
                if (score < best.first) winners = 0;
                winners += score <= best.first;
                best = std::min(best,{score,text});
            }
            out << model << '\t' << (*prefix ? prefix : "-") << '\t' << family.orders[i] << '\t'
                << family.base.size() << '\t' << std::setprecision(17) << total << '\t' << best.first
                << '\t' << best.second << '\t' << winners << '\n';
        }
    }
}

void emit(std::ostream& out, std::string const& source, Neighborhood& index, Family const& family) {
    for (unsigned i = 0; i < family.orders.size(); ++i) {
        auto count = index.counts[i];
        out << source << '\t' << family.orders[i] << '\t' << index.windows() << '\t'
            << count.exact << '\t' << count.near << '\t' << count.documents << '\n';
    }
    index.restart();
}
}

int main(int argc, char** argv) {
    if (argc != 4) return 1;
    language::Path input(argv[1]), weights(argv[2]), output(argv[3]);
    auto x = read_pattern("z13"), y = read_pattern("z32");
    Counter counter(x.symbols,y.symbols,x.distinct+"CO");
    Pins units;
    if (!units.add(y.symbols.substr(6,6),"INCHES") || !units.add(y.symbols.substr(25,7),"RADIANS"))
        throw std::logic_error("Inconsistent units");
    Family family(x,units,counter);
    std::ofstream scores(output / "scores.tsv"), matches(output / "matches.tsv");
    if (!scores || !matches) return 2;
    scores << "model\tprefix\torder\treadings\tmass\tbest\tword\tties\n";
    matches << "source\torder\twindows\texact\twithin_one\tdocuments\n";
    for (std::string model : {"general","author"})
        rank(scores,family,model,weights / (model+".loss"));
    if (!scores.flush()) return 2;
    Neighborhood index(family);
    auto first = language::document("data/solutions/z408.txt");
    auto second = language::document("data/solutions/z340.txt");
    if (first.size() != 408 || second.size() != 340) throw std::runtime_error("Incorrect plaintext length");
    index.scan(first.substr(0,390));
    emit(matches,"z408",index,family);
    index.scan(second);
    emit(matches,"z340",index,family);
    language::Sources data(input);
    auto measure = [&](std::string const& name, auto const& docs) {
        for (auto const& doc : docs) index.scan(doc);
        emit(matches,name,index,family);
    };
    measure("early",data.letters);
    measure("later",data.later);
    measure("brown_train",data.train);
    measure("brown_held",data.held);
    std::ifstream f(input / "general.txt");
    std::string line;
    unsigned n = 0;
    std::vector<std::string> held;
    while (std::getline(f,line)) {
        if (n++ % 97) index.scan(line);
        else held.push_back(line);
    }
    if (n != 1244 || !f.eof()) throw std::runtime_error("Incomplete book shard");
    emit(matches,"books_train",index,family);
    measure("books_held",held);
    return matches.flush() ? 0 : 2;
}
