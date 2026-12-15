#include "overlap.hpp"
#include "solution.hpp"
#include "pattern.hpp"

#include <set>

#include <iomanip>
#include <iostream>

int main() {
    Solution old("z408"), next("z340");
    std::string a, b, signs;
    for (int i = 0; i < 128; ++i) {
        auto l = old.assignment(i), r = next.assignment(i);
        if (l && r) {
            signs += i;
            a += l;
            b += r;
        }
    }
    int n = overlap::shared(a, b);
    auto hist = overlap::Distribution(a, n).histogram(b);
    auto total = overlap::factorial(a.size());
    mpz_class remaining = total;
    std::cout << std::setprecision(12);
    std::cout << "pairs\tpermutations\tprobability\tat_least\n";
    for (int k = 0; k <= n; ++k) {
        std::cout << k << '\t' << hist[k] << '\t' << mpq_class(hist[k], total).get_d() << '\t'
                  << mpq_class(remaining, total).get_d() << '\n';
        remaining -= hist[k];
    }
    std::set<char> affected;
    std::vector<std::string> pairs;
    for (size_t i = 0; i < signs.size(); ++i)
        for (size_t j = i + 1; j < signs.size(); ++j) {
            if (a[i] != a[j] || b[i] != b[j]) continue;
            if (!affected.insert(signs[i]).second || !affected.insert(signs[j]).second)
                throw std::logic_error("Pairs are not disjoint");
            pairs.push_back({signs[i], signs[j]});
        }
    auto x = read_pattern("z13").symbols, y = read_pattern("z32").symbols;
    auto raw = read_pattern("z408").symbols + read_pattern("z340").symbols;
    std::cout << "set\tknown\tintact\tat_least\tcapitals\tfrequency\tboth\n";
    auto report = [&](std::string_view label, auto include) {
        int count = std::ranges::count_if(signs, include);
        int intact = std::ranges::count_if(pairs, [&](auto const& p) { return include(p[0]) && include(p[1]); });
        auto exact = overlap::covered(signs.size(), pairs.size(), count);
        mpz_class upper = std::accumulate(exact.begin() + intact, exact.end(), mpz_class(0));
        std::cout << label << '\t' << count << '\t' << intact << '\t'
                  << mpq_class(upper, overlap::choose(signs.size(), count)).get_d();
        for (int model = 1; model <= 3; ++model) {
            auto bin = [&](char c) {
                int letters = (model & 1) && c >= 'A' && c <= 'Z';
                int n = std::ranges::count(raw, c);
                int frequency = (model & 2) ? (n >= 10) + (n >= 15) + (n >= 20) : 0;
                return letters * 4 + frequency;
            };
            overlap::Sizes levels(8), selected(8), endpoints;
            for (auto c : signs) {
                ++levels[bin(c)];
                selected[bin(c)] += include(c);
            }
            for (auto const& p : pairs)
                for (auto c : p) endpoints.push_back(bin(c));
            auto hist = overlap::stratified(levels, selected, endpoints);
            mpz_class sum = std::accumulate(hist.begin(), hist.end(), mpz_class(0));
            mpz_class tail = std::accumulate(hist.begin() + intact, hist.end(), mpz_class(0));
            std::cout << '\t' << mpq_class(tail, sum).get_d();
        }
        std::cout << '\n';
    };
    report("z13", [&](char c) { return x.find(c) != std::string::npos; });
    report("z32", [&](char c) { return y.find(c) != std::string::npos; });
    report("union", [&](char c) { return (x + y).find(c) != std::string::npos; });
    report("z32_only", [&](char c) { return y.find(c) != std::string::npos && x.find(c) == std::string::npos; });
    report("z32_only_single", [&](char c) { return std::ranges::count(y, c) == 1 && x.find(c) == std::string::npos; });
}
