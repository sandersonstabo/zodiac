#include "lapses.hpp"

#include <iostream>

namespace {

void census(std::string const& code, size_t start, size_t end, bool printed) {
    auto t = lapses::section(code,start,end,printed);
    std::string sites;
    for (auto const& v : t.edits) {
        if (!sites.empty()) sites += ',';
        sites += std::to_string(v.reading+1);
    }
    for (unsigned mask = 0; mask < (1u<<t.edits.size()); ++mask) {
        auto result = lapses::evaluate(t,mask);
        std::cout << code << '\t' << start+1 << '\t' << end << '\t' << (printed ? "printed" : "reading")
                  << '\t' << sites << '\t' << t.decision(mask) << '\t' << std::popcount(mask);
        if (!result) {
            std::cout << "\t-\t-\t-\n";
            continue;
        }
        std::cout << '\t' << result->total << '\t' << result->changed << '\t';
        for (size_t i = 0; i < result->letters.size(); ++i) {
            auto const& letter = result->letters[i];
            if (i) std::cout << ',';
            std::cout << letter.cost;
        }
        std::cout << '\n';
    }
}

void concentration(std::string const& code, std::optional<size_t> ignore = std::nullopt) {
    auto t = lapses::section(code,0,reading_order(code).size(),false);
    for (char c = 'A'; c <= 'Z'; ++c) {
        auto r = lapses::population(t,c,ignore);
        if (r.selected.empty() || (ignore && c != 'A')) continue;
        std::cout << code << '\t' << c << '\t' << (ignore ? *ignore+1 : 0) << '\t' << r.stream
                  << '\t' << r.selected << '\t' << r.together() << '\t' << r.choices() << '\n';
    }
}
}

int main(int argc, char** argv) {
    if (argc == 2 && std::string_view(argv[1]) == "concentration") {
        std::cout << "code\tletter\texcluded\tsigns\tsubstitutions\ttogether\tchoices\n";
        concentration("z408");
        concentration("z408",97);
        concentration("z408",146);
        concentration("z340");
        return 0;
    }
    if (argc != 1) return 1;
    std::cout << "code\tstart\tend\torder\tsites\tdecisions\tmoves\tadditional\taffected\tby_letter\n";
    census("z408",0,272,true);
    census("z408",0,390,true);
    for (auto printed : {true,false}) {
        census("z340",0,153,printed);
        census("z340",153,306,printed);
        census("z340",0,306,printed);
        census("z340",0,340,printed);
    }
}
