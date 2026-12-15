#include "appearances.hpp"
#include <iostream>
#include <set>

namespace {
using namespace mass;

struct Both {
    CountsByStart direct, rotation;
};

Both calculate(Counter const& counter, Appearances const& placements, Pins const& pins) {
    Both counts;
    placements.each(pins,[&](Match const& m) {
        counts.direct.record(m,counter.direct(m.pin));
        counts.rotation.record(m,counter.rotation(m.pin));
    });
    return counts;
}

void write(std::string const& rule, std::string const& type, Counts const& counts) {
    for (auto const& [key,n] : counts)
        std::cout << rule << '\t' << type << '\t' << key.first << '\t' << key.second << '\t' << n << '\n';
}

void report(std::string const& rule, CountsByStart const& counts) {
    auto totals = exact(counts.selected);
    mpz_class total = 0, product = 0;
    for (auto const& [key,n] : totals) {
        total += n;
        product += n*key.first*key.second;
    }
    if (total != counts.selected.at({0,0}) || product != counts.selected.at({1,1}))
        throw std::logic_error("Inconsistent inversion");
    write(rule,"selected",counts.selected);
    write(rule,"exact",totals);
    write(rule,"starts",counts.placements);
}

mpz_class contains(CountsByStart const& counts) {
    mpz_class both = 0;
    for (auto const& [key,n] : counts.selected) {
        if (!key.first || !key.second) continue;
        if ((key.first+key.second)%2) both -= n;
        else both += n;
    }
    return both;
}

void marginals(Counter const& counter, Appearances const& placements, std::string const& signs) {
    std::cout << "sign\tletter\tdirect\trotation\n";
    std::vector<std::pair<char,char>> jobs;
    for (char sign : signs) for (char letter : std::string_view("RADINSCHEB"))
        jobs.emplace_back(sign,letter);
    std::vector<std::pair<mpz_class,mpz_class>> answers(jobs.size());
    #pragma omp parallel for schedule(dynamic,1)
    for (unsigned i = 0; i < jobs.size(); ++i) {
        Pins fixed;
        fixed.bind(jobs[i].first,jobs[i].second);
        auto counts = calculate(counter,placements,fixed);
        answers[i] = {contains(counts.direct),contains(counts.rotation)};
    }
    for (unsigned i = 0; i < jobs.size(); ++i)
        std::cout << jobs[i].first << '\t' << jobs[i].second << '\t'
                  << answers[i].first << '\t' << answers[i].second << '\n';
}

void readings(Counter const& counter, Appearances const& placements, std::string const& x) {
    std::set<std::string> words;
    std::string word;
    while (std::getline(std::cin,word)) words.insert(word);
    std::cout << "id\ttotal\trotation\tdirect\tstarts\tsmallest\tlargest\n";
    unsigned id = 0;
    for (auto const& text : words) {
        Pins fixed;
        if (!fixed.add(x,text)) throw std::invalid_argument("Inconsistent short reading");
        auto counts = calculate(counter,placements,fixed);
        mpz_class low = 0, high = 0;
        unsigned hits = 0;
        for (auto const& [key,n] : counts.rotation.placements) if (n != 0) {
            if (hits == 0 || n < low) low = n;
            if (n > high) high = n;
            ++hits;
        }
        std::cout << ++id << '\t' << counts.rotation.selected.at({0,0}) << '\t'
                  << contains(counts.rotation) << '\t' << contains(counts.direct)
                  << '\t' << hits << '\t' << low << '\t' << high << '\n';
    }
}
}

int main(int argc, char** argv) {
    if (argc != 3) return 1;
    auto x = read_pattern("z13"), y = read_pattern("z32");
    std::string frame = x.distinct;
    std::string_view dimensions(argv[1]), mode(argv[2]);
    if (dimensions == "10") frame += "CO";
    else if (dimensions == "11") frame += "C9O";
    else return 1;
    Counter counter(x.symbols,y.symbols,frame);
    Appearances placements(y.symbols,"RADIANS","INCHES");
    if (mode == "population") {
        auto counts = calculate(counter,placements,{});
        std::cout << "rule\tmeasure\tr\ti\tkeys\n";
        report("direct",counts.direct);
        report("rotation",counts.rotation);
    } else if (mode == "letters") marginals(counter,placements,x.distinct);
    else if (mode == "readings") readings(counter,placements,x.symbols);
    else return 1;
    return std::cout ? 0 : 2;
}
