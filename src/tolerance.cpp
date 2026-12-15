#include "tolerance.hpp"
#include "keys.hpp"
#include <iostream>

void report(std::string_view label, Totals const& alone, Totals const& projected, Totals const& complete) {
    mpz_class a = 0, b = 0, c = 0;
    for (unsigned i = 0; i < 3; ++i) {
        a += alone[i];
        b += projected[i];
        c += complete[i];
        std::cout << label << '\t' << i << '\t' << a << '\t' << b << '\t' << c << '\n';
    }
}

int main() {
    auto x = read_pattern("z13"), y = read_pattern("z32");
    std::cout << "cipher\tallowed_breaks\talone\tprojected\textendible\n";
    Totals short_only{}, short_joint{};
    Partitions(x.distinct, "", "").each([&](auto const& blocks) {
        mpz_class assignments = 1;
        unsigned a = 0, b = 0, left = 26;
        for (auto mask : blocks) {
            auto group = subset(x.distinct, mask);
            assignments *= left--;
            a += break_count(group, x.symbols, "");
            b += break_count(group, x.symbols, y.symbols);
        }
        if (a < 3) short_only[a] += assignments;
        if (b < 3) short_joint[b] += assignments;
    });
    report("Z13", short_only, short_joint, short_joint);
    Runs runs(x, y);
    CostTable table(x, y, runs);
    Boundary boundary(x, y, runs);
    std::vector<RunPolynomial> polys;
    for (unsigned n = 1; n <= runs.core.size(); ++n) polys.emplace_back(runs.lengths, n, 26);
    Totals long_only{}, projected{};
    Partitions(runs.core, "", "").each([&](auto const& blocks) {
        auto const& poly = polys.at(blocks.size() - 1);
        auto a = poly.count(blocks, table, false);
        auto b = poly.count(blocks, table, true);
        for (unsigned i = 0; i < 3; ++i) {
            long_only[i] += a[i];
            projected[i] += b[i];
        }
        boundary.count(blocks, runs, table);
    });
    auto full = projected;
    mpz_class labelings;
    mpz_fac_ui(labelings.get_mpz_t(), 26);
    uint64_t total = 0;
    for (unsigned i = 0; i <= 3; ++i)
        for (unsigned j = 0; j <= 3; ++j) {
            auto multiplicity = boundary.shifts[i][j];
            if (j < i && multiplicity) throw std::logic_error("Break count decreased");
            total += multiplicity;
            if (i < 3) full[i] -= multiplicity * labelings;
            if (j < 3) full[j] += multiplicity * labelings;
        }
    std::array<mpz_class, 30> partitions{};
    partitions[0] = 1;
    for (unsigned n = 1; n <= 29; ++n) {
        for (unsigned k = n; k > 0; --k) partitions[k] = partitions[k-1] + k * partitions[k];
        partitions[0] = 0;
    }
    if (total != partitions[25] + partitions[26]) throw std::logic_error("Missing boundary states");
    if (long_only[0] != count_keys("", y.symbols, 26).keys) throw std::logic_error("Z32 count disagrees");
    auto shared = x.symbols;
    std::erase_if(shared, [&](char c) { return y.symbols.find(c) == std::string::npos; });
    if (projected[0] != count_keys(shared, y.symbols, 26).keys) throw std::logic_error("Projection disagrees");
    report("Z32", long_only, projected, full);
}
