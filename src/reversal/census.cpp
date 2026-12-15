#include "directions.hpp"
#include "route.hpp"
#include "../history.hpp"
#include <iostream>

namespace reversal {
void history_table(std::string const& directory, std::string const& x, std::string const& y) {
    auto candidates = history::short_sets(directory).at("combined");
    auto strict = candidates;
    std::erase_if(strict, [](auto const& word) { return word.size() != 13; });
    auto long_side = history::select(directory+"/direct.tsv",1,32,0);
    auto left = copies(x);
    auto right = copies(y);
    std::cout << "short_start\tlong_start\tpool\tcount\tshort\tlong\texact\tone\ttwo\tmore\n";
    for (unsigned a = 0; a < left.size(); ++a)
        for (unsigned b = 0; b < right.size(); ++b)
            for (bool adjusted : {false,true}) {
                auto const& sample = adjusted ? candidates : strict;
                auto result = history::joint(left[a],right[b],sample,long_side);
                auto eligible = history::strict(left[a],sample);
                auto compatible = history::strict(right[b],long_side);
                std::cout << a << '\t' << b << '\t' << (adjusted ? "edit" : "literal") << '\t'
                          << sample.size() << '\t' << eligible.size() << '\t' << compatible.size();
                for (auto count : result) std::cout << '\t' << count;
                std::cout << '\n';
            }
}

void units_table(std::string const& x, std::string const& y) {
    auto left = copies(x);
    auto right = copies(y);
    std::cout << "short_start\tlong_start\tpopulation\tfirst\tsecond\tintersection\tunion\n";
    for (unsigned a = 0; a < left.size(); ++a) for (unsigned b = 0; b < right.size(); ++b) {
        units::Tables index(units::Layout(left[a],right[b],"RADIANS","INCHES"));
        auto census = units::Population(index).rotation();
        units::Quantity first = 0, second = 0, both = 0;
        for (unsigned i = 0; i <= units::capacity; ++i) for (unsigned j = 0; j <= units::capacity; ++j) {
            auto n = census.lengths[i][j];
            if (i) first += n;
            if (j) second += n;
            if (i && j) both += n;
        }
        std::cout << a << '\t' << b << '\t' << census.total() << '\t' << first << '\t' << second << '\t'
                  << both << '\t' << first+second-both << '\n';
    }
}

void directions_table(std::string const& x, std::string const& y) {
    auto counts = Directions(x,y,"RADIANS","INCHES").count();
    std::cout << "active\tmask\tprinted\tfirst_backwards\tsecond_backwards\tboth_backwards\treadings\n";
    for (auto const& [key,count] : counts) for (unsigned i = 0; i < count.size(); ++i) if (count[i]) {
        std::cout << (key.empty() ? "-" : key) << '\t' << i;
        for (unsigned j = 0; j < 4; ++j) std::cout << '\t' << ((i >> (2*j)) & 3);
        std::cout << '\t' << count[i] << '\n';
    }
}
}

int main(int argc, char** argv) {
    if (argc < 2 || argc > 3) return 1;
    std::string mode = argv[1];
    auto x = read_pattern("z13").symbols, y = read_pattern("z32").symbols;
    if (mode == "history" && argc == 3) reversal::history_table(argv[2],x,y);
    else if (mode == "units" && argc == 2) reversal::units_table(x,y);
    else if (mode == "directions" && argc == 2) reversal::directions_table(x,y);
    else return 1;
    return std::cout ? 0 : 2;
}
