#pragma once

#include "pattern.hpp"
#include <charconv>
#include <filesystem>

namespace separators {
using Path = std::filesystem::path;

inline uint64_t integer(std::string_view token) {
    uint64_t value;
    auto end = token.data()+token.size();
    auto [last,status] = std::from_chars(token.data(),end,value);
    if (status != std::errc{} || last != end) throw std::invalid_argument("Invalid count");
    return value;
}

inline std::string_view take(std::string_view& rest) {
    auto end = rest.find(',');
    auto piece = rest.substr(0,end);
    if (end == rest.npos) rest = {};
    else rest.remove_prefix(end+1);
    return piece;
}

template<class Visit>
void parse(Path const& path, bool csv, Visit action) {
    std::ifstream input(path);
    std::string row;
    if (csv && !std::getline(input,row)) throw std::invalid_argument("Missing header");
    while (std::getline(input,row)) {
        if (!row.empty() && row.back()=='\r') row.pop_back();
        if (row.empty()) continue;
        action(std::string_view(row));
    }
    if (!input.eof()) throw std::runtime_error("Cannot read population data");
}

inline std::array<Cohort,3> populations(Path const& folder) {
    Cohort counted{"weighted"}, modern{"uniform"}, earlier{"earlier"};
    modern.initials.fill(1);
    earlier.initials.fill(1);
    parse(folder/"births.csv",true,[&](std::string_view row) {
        auto year = integer(take(row));
        if (year < 1900 || year > 1955) return;
        std::string word(take(row));
        take(row);
        auto n = integer(take(row));
        for (auto& c : word) if (c >= 'a' && c <= 'z') c += 'A'-'a';
        if (word.empty() || !std::ranges::all_of(word,uppercase)) throw std::invalid_argument("Invalid given name");
        counted.initials[word.front()-'A'] += n;
        if (word.size() == 4) {
            counted.first[word] += n;
            modern.first[word] = earlier.first[word] = 1;
        }
    });
    parse(folder/"surnames.csv",true,[&](std::string_view row) {
        std::string word(take(row));
        if (word.size()!=4 || !std::ranges::all_of(word,uppercase)) return;
        take(row);
        counted.last[word] += integer(take(row));
        modern.last[word] = 1;
    });
    parse(folder/"old.txt",false,[&](std::string_view row) {
        std::string word(row.substr(0,row.find_first_of(" \t")));
        if (word.size()==4 && std::ranges::all_of(word,uppercase)) earlier.last[word] = 1;
    });
    if (counted.first.empty() || counted.last.empty() || earlier.last.empty())
        throw std::runtime_error("Missing name weights");
    return {std::move(counted),std::move(modern),std::move(earlier)};
}
}
