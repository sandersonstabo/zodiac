#include "placements.hpp"
#include "../rotation/edits.hpp"
#include <iostream>
#include <set>

namespace units {
struct Coverage {
    std::array<unsigned,4> counts{};
    int minimum = 14;
    Placement position{};
    std::string witness;

    void output(std::ostream& out, std::string const& word, std::string_view order, unsigned direct) const {
        out << word << '\t' << order << '\t' << direct;
        for (unsigned n : counts) out << '\t' << n;
        if (minimum == 14) out << "\timpossible\t-\t-\t-\n";
        else out << '\t' << minimum << '\t' << position.first+1 << '\t' << position.second+1
                 << '\t' << witness << '\n';
    }
};

class Cases {
    Tables tables;
    edits::Model solver;
    std::array<std::vector<edits::Groups>,2> observations;
    edits::Bits fixed;

    Coverage check(std::string const& word, unsigned order, Positions const& allowed) const {
        Coverage found;
        auto left = edits::read(word);
        bool extendible = solver.minimum(left,0).changes == 0;
        for (unsigned i = 0; i < observations[order].size(); ++i) {
            auto full = edits::combine(left,observations[order][i]);
            int limit = extendible ? std::max(2,found.minimum-1) : 2;
            auto result = solver.minimum(full,limit,fixed);
            if ((result.changes == 0) != allowed.has(i))
                throw std::logic_error("Placement disagreement");
            ++found.counts.at(std::min(3,result.changes));
            if (extendible && result.changes < found.minimum) {
                found.minimum = result.changes;
                found.position = tables.layout.positions[order][i];
                std::string witness = solver.witness(full,result);
                if (!witness.starts_with(word)) throw std::logic_error("Changed a locked reading");
                found.witness = witness.substr(word.size());
            }
        }
        return found;
    }

public:
    explicit Cases(Layout const& layout) : tables(layout), solver(layout.x,layout.y),
        fixed(edits::single(layout.x.size())-1) {
        for (unsigned order = 0; order < 2; ++order)
            for (auto const& placement : layout.positions[order])
                observations[order].push_back(edits::read(placement.text,layout.x.size()));
    }

    void examine(std::string const& word, std::ostream& out) const {
        auto [plain,rotation] = tables.evaluate(word);
        for (unsigned o = 0; o < 2; ++o) {
            Coverage found = check(word,o,rotation.orders[o]);
            found.output(out,word,o ? "reverse" : "forward",plain.orders[o].count());
        }
    }
};
}

int main() {
    units::Cases samples(units::actual());
    std::set<std::string> words;
    std::string word;
    while (std::getline(std::cin,word)) words.insert(word);
    if (!std::cin.eof() || words.empty()) throw std::invalid_argument("Expected uppercase Z13 candidates");
    std::cout << "reading\torder\tdirect\texact\tone\ttwo\tmore\tminimum\tfirst\tsecond\twitness\n";
    for (auto const& text : words) samples.examine(text,std::cout);
    return std::cout ? 0 : 2;
}
