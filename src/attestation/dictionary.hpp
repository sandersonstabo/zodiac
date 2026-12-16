#pragma once

#include "cover.hpp"
#include "../spacing/lexicon.hpp"
#include <map>

namespace attestation {
using Folder = std::filesystem::path;

inline Dictionary compile(Folder const& input, Folder const& terms, Folder const& out) {
    auto books = spacing::training(input);
    std::ifstream counts(terms);
    std::string token, last;
    using Count = uint64_t;
    Count brown, early, rawA = 0, rawB = 0, totalA = 0, totalB = 0;
    std::map<std::string,std::pair<Count,Count>> eligible;
    while (counts >> token) {
        if (last >= token || !std::ranges::all_of(token,spacing::capital) || !(counts >> brown >> early) || (!early && !brown))
            throw std::invalid_argument("Bad counts");
        last = token;
        rawA += early;
        rawB += brown;
        if (token.size() == 1 && token != "I" && token != "A") continue;
        if (books[token] < 5) brown = 0;
        if (!early && !brown) continue;
        eligible[token] = {early,brown};
        totalA += early;
        totalB += brown;
    }
    if (!counts.eof() || rawA != 1900 || rawB != 804289 || !totalA || !totalB)
        throw std::invalid_argument("Incomplete training sample");
    std::array<size_t,kinds> sizes{};
    Dictionary lexicon;
    for (auto const& [word,pair] : eligible) {
        auto [a,b] = pair;
        sizes[0] += a != 0;
        sizes[1] += b != 0;
        ++sizes[2];
        if (word.size() > 14) continue;
        double u = double(a)/totalA, v = double(b)/totalB;
        Prices costs{a ? -std::log(u) : infinity,b ? -std::log(v) : infinity,-std::log((u+v)/2)};
        lexicon.add(word,costs);
    }
    std::ofstream log(out/"vocabulary.tsv");
    log << "group\ttypes\ttokens\n" << "early\t" << sizes[0] << '\t' << totalA << '\n'
        << "english\t" << sizes[1] << '\t' << totalB << '\n' << "union\t" << sizes[2] << "\t-\n";
    if (!log.flush()) throw std::runtime_error("No vocabulary output");
    return lexicon;
}
}
