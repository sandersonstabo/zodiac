#include "rotation/recognition.hpp"

#include <iostream>

int main(int argc, char** argv) {
    if (argc != 2 || std::string_view(argv[1]) != "--calibration") return 1;
    std::cout << "source\tkind\ti\tj\tedits\tdirect\tspell\tsigns\tchanged\textra\t"
                 "direct_a\tspell_a\tsigns_a\tchanged_a\textra_a\n";
    for (std::string code : {"z408","z340","z340_printed"}) {
        auto samples = edits::samples(code,2000);
        std::vector<std::string> rows(samples.size());
        #pragma omp parallel for schedule(dynamic)
        for (size_t i = 0; i < samples.size(); ++i) rows[i] = misprints::recognize(samples[i]);
        for (auto const& row : rows) std::cout << row;
    }
}
