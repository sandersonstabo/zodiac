#pragma once

#include "coupling.hpp"
#include "routes.hpp"

#include <array>
#include <map>
#include <set>

namespace history {
using Strings = std::set<std::string>;
using Catalog = std::map<std::string, Strings>;

inline Strings select(std::string const& path, unsigned field, size_t width, int margin) {
    std::ifstream input(path);
    std::string line;
    if (!std::getline(input, line)) throw std::invalid_argument("Missing table " + path);
    Strings strings;
    while (std::getline(input, line)) {
        std::istringstream row(line);
        std::string word;
        for (unsigned i = 0; i <= field; ++i)
            if (!std::getline(row, word, '\t')) throw std::invalid_argument("Incomplete table " + path);
        if (word.size() + margin < width || word.size() > width + margin) continue;
        if (std::ranges::all_of(word, uppercase)) strings.insert(word);
    }
    return strings;
}

inline Catalog short_sets(std::string const& directory) {
    Catalog pools;
    std::string base = "research/history/";
    pools["generated"] = select(base + "strings.tsv", 0, 13, 0);
    pools["filtered"] = select(base + "filtered.tsv", 0, 13, 0);
    pools["published_forms"] = select(base + "forms.tsv", 1, 13, 1);
    pools["wiki"] = select(directory + "/w13.tsv", 3, 13, 1);
    pools["audit"] = select(directory + "/published.tsv", 1, 13, 1);
    pools["combined"] = pools["wiki"];
    auto& both = pools["combined"];
    both.insert(pools["generated"].begin(), pools["generated"].end());
    return pools;
}

inline Strings strict(std::string_view signs, Strings const& input) {
    Strings result;
    Pattern pattern(signs);
    for (auto const& text : input)
        if (pattern.matches(text)) result.insert(text);
    return result;
}

inline std::string signature(std::string_view signs, std::string_view plain,
                             std::string_view labels = coupling::shared) {
    std::string result;
    for (auto c : labels) result += plain.at(signs.find(c));
    return result;
}

inline std::vector<std::string> placements(std::string_view signs) {
    std::vector<std::string> result;
    std::string capitals;
    for (auto c : signs)
        if (uppercase(c) && std::ranges::count(signs, c) == 1) capitals += c;
    for (char a : capitals) for (char b : capitals) for (char c : capitals)
        if (a != b && b != c && a != c) result.push_back(std::string{a, b, c} + "[z");
    return result;
}

inline std::vector<std::string> permutations() {
    std::string s(coupling::shared);
    std::ranges::sort(s);
    std::vector<std::string> result;
    do result.push_back(s); while (std::next_permutation(s.begin(), s.end()));
    return result;
}

inline std::string omit(std::string const& input, size_t index) {
    return input.substr(0, index) + input.substr(index + 1);
}

using Counts = std::array<uint64_t, 4>;

struct Index {
    std::map<std::string, int> full;
    std::array<std::map<std::string, int>, 5> partial;

    Index(std::string_view signs, Strings const& solved, bool unique) {
        for (auto const& text : solved) {
            auto key = signature(signs, text);
            if (unique && full.contains(key)) continue;
            ++full[key];
            for (size_t i = 0; i < 5; ++i) ++partial[i][omit(key, i)];
        }
    }

    Counts assess(std::string_view right, Strings const& large, std::string_view labels) const {
        Counts c{};
        auto count = [](auto const& table, auto const& word) {
            auto it = table.find(word);
            return it == table.end() ? 0 : it->second;
        };
        for (auto const& message : large) {
            auto key = signature(right, message, labels);
            int exact = count(full, key);
            int total = exact;
            for (size_t i = 0; i < 5; ++i) total += count(partial[i], omit(key, i)) - exact;
            c[0] += exact;
            c[1] += total;
            c[2] += count(partial[4], omit(key, 4));
            c[3] += total > 0;
        }
        return c;
    }
};

inline std::array<uint64_t, 4> joint(std::string const& x, std::string const& y,
                                      Strings const& short_text, Strings const& long_text) {
    std::array<uint64_t, 4> result{};
    coupling::Layout first(x), second(y);
    std::vector<coupling::Evidence> guesses;
    for (auto const& text : long_text) guesses.push_back(second.read(text));
    for (auto const& text : short_text) {
        auto lhs = first.read(text);
        for (auto const& rhs : guesses) ++result[coupling::distance(lhs, rhs)];
    }
    return result;
}
}
