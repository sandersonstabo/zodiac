#include "alignment.hpp"

#include <iostream>

namespace {
void report(std::string const& x, std::string const& y, int depth, bool broad) {
    alignment::Collection input(x, y, depth, broad);
    auto n = input.forms.size();
    auto totals = n <= 64 ? alignment::count<1>(x, input) :
                  n <= 128 ? alignment::count<2>(x, input) :
                  n <= 256 ? alignment::count<4>(x, input) : alignment::count<14>(x, input);
    auto observed = alignment::Masks<14>(input).assess(input.observed());
    for (size_t i = 0; i < totals.size(); ++i) {
        auto const& t = totals[i];
        std::cout << (broad ? "combined" : "single") << '\t' << depth << '\t' << n << '\t'
                  << alignment::populations[i] << '\t' << t.size << '\t' << t.four << '\t'
                  << t.tight << '\t' << t.five << '\t' << observed.five << '\n';
    }
}
}

int main() {
    auto x = read_pattern("z13").symbols, y = read_pattern("z32").symbols;
    std::cout << "projections\tdepth\tsearches\tpool\tplacements\tfour\tnear_five\tfive\tactual_five\n";
    for (bool broad : {false, true})
        for (int depth : {0, 1, 2}) report(x, y, depth, broad);
}
