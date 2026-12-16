#include "assessment.hpp"
#include "../spacing/vocabulary.hpp"
#include <chrono>

int main(int argc, char** argv) {
    using namespace shortwords;
    if (argc < 2 || argc > 4) return 1;
    auto rows = eligibility();
    Corpus corpus(spacing::data(argc,argv),{13});
    boxes::Store bank(corpus);
    std::string signs;
    columns();
    unsigned n = 0;
    while (std::cin >> signs) {
        auto start = std::chrono::steady_clock::now();
        auto result = evaluate<2>(rows,corpus,Arrangement(signs));
        if (result[0].volume!=128970316800ull || result[1].volume!=23023311208ull)
            throw std::logic_error("Route changed the number of possible readings");
        report(bank,signs,"common",result[0]);
        report(bank,signs,"union",result[1]);
        std::cout.flush();
        auto elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
        std::cerr << ++n << ' ' << signs << ' ' << elapsed << " seconds\n";
    }
    return !n || !std::cin.eof();
}
