#include "swap.hpp"
#include "../spacing/vocabulary.hpp"

int main(int argc, char** argv) {
    using namespace shortwords;
    if (argc < 2 || argc > 4) return 1;
    auto rows = eligibility();
    std::vector<std::vector<Alternative>> differences(sequenceCount);
    #pragma omp parallel for schedule(dynamic,64)
    for (unsigned i = 0; i < sequenceCount; ++i)
        differences[i] = contrast(rows[i]);
    rows.clear();
    Corpus corpus(spacing::data(argc,argv),{13});
    boxes::Store bank(corpus);
    auto results = evaluate<6>(differences,corpus,Arrangement{});
    constexpr std::array<uint64_t,3> volumes{198057600,34604384,20356174};
    constexpr std::array<std::string_view,3> reasons{"cycles","both","placements"};
    std::string printed(Arrangement::original);
    std::string exchanged = printed;
    std::swap(exchanged.at(printed.find('z')),exchanged.at(printed.find('K')));
    columns();
    for (unsigned i = 0; i < results.size(); ++i) {
        if (results[i].volume != volumes[i/2]) throw std::logic_error("Incorrect number of exchanges");
        report(bank,i%2 ? exchanged : printed,reasons[i/2],results[i]);
    }
}
