#include "keys.hpp"
#include <iostream>
#include <map>

struct Occupancy {
    unsigned repeats, symbols;
    auto operator<=>(Occupancy const&) const = default;
};

mpz_class power(unsigned base, unsigned exponent) {
    mpz_class result;
    mpz_ui_pow_ui(result.get_mpz_t(), base, exponent);
    return result;
}

int main() {
    auto x = read_pattern("z13");
    auto y = read_pattern("z32");
    std::map<Occupancy, mpz_class> totals{{{0, 0}, 1}};
    for (unsigned i = 0; i < 24; ++i) {
        std::map<Occupancy, mpz_class> next;
        for (auto const& [state, count] : totals) {
            auto [b, d] = state;
            if (d) next[state] += count * d;
            next[{b + (i < 3), d + 1}] += count * (26 - d);
        }
        totals.swap(next);
    }
    auto joint = count_keys(x.symbols, y.symbols, 26, Rule::Reordered).keys;
    auto short_count = count_keys(x.symbols, "", 26, Rule::Reordered).keys;
    mpz_class after = 0, valid = 0, check = 0;
    unsigned minimum = 26 * 26 * 26, maximum = 0;
    for (auto const& [state, count] : totals) {
        auto [b, d] = state;
        for (unsigned extra = 0; extra <= 3; ++extra) {
            mpz_class assignments = 0;
            for (unsigned j = 0; j <= extra; ++j) {
                mpz_class ways;
                mpz_bin_uiui(ways.get_mpz_t(), extra, j);
                ways *= power(d + j, 3);
                if ((extra - j) % 2) assignments -= ways;
                else assignments += ways;
            }
            mpz_class choices;
            mpz_bin_uiui(choices.get_mpz_t(), 26 - d, extra);
            if (!choices) continue;
            assignments *= count * choices * power(26 - d, 2);
            after += assignments;
            unsigned extensions = (26 - d - extra) * (26 - d) * (25 - b);
            if (!extensions) continue;
            valid += assignments;
            check += assignments * extensions;
            minimum = std::min(minimum, extensions);
            maximum = std::max(maximum, extensions);
        }
    }
    if (joint != check || short_count != power(26, 4) * power(25, 4))
        throw std::logic_error("Reordered counts disagree");
    std::cout << "short\tlong\tprojected\textendible\tjoint\tminimum\tmaximum\n"
              << short_count << '\t' << power(26, 29) << '\t' << after << '\t' << valid << '\t' << joint << '\t'
              << minimum << '\t' << maximum << '\n';
}
