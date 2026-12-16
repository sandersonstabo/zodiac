#include "regions.hpp"
#include <iostream>

int main() {
    using namespace shortwords;
    Families families(read_pattern("z13").symbols,read_pattern("z32").symbols);
    size_t n = families.cases.size();
    std::vector<uint64_t> count(n), boxes(n);
    uint64_t unique = 0;
    #pragma omp parallel
    {
        std::vector<uint64_t> local(n), occurrences(n);
        uint64_t work = 0;
        #pragma omp for schedule(dynamic,128)
        for (unsigned code = 0; code < sequenceCount; ++code) {
            auto v = letters(code);
            for (auto const& row : families.regions(v)) {
                ++work;
                auto size = volume(row.box);
                for (size_t j : row.indices) {
                    local[j] += size;
                    ++occurrences[j];
                }
            }
        }
        #pragma omp critical
        {
            for (size_t j = 0; j < n; ++j) {
                count[j] += local[j];
                boxes[j] += occurrences[j];
            }
            unique += work;
        }
    }
    std::cout << "domain\tradians\tinches\tsets\treadings\n";
    for (size_t j = 0; j < n; ++j) {
        auto const& test = families.cases[j];
        std::cout << test.name << '\t' << test.r << '\t' << test.i << '\t' << boxes[j] << '\t' << count[j] << '\n';
    }
    std::cerr << unique << " distinct rows\n";
}
