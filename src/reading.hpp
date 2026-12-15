#pragma once

#include "pattern.hpp"
#include "solution.hpp"

#include <algorithm>
#include <numeric>
#include <sstream>
#include <vector>

inline bool uppercase(char letter) {
    return letter >= 'A' && letter <= 'Z';
}

inline std::string in_order(std::string_view raw, std::vector<size_t> const& positions) {
    if (raw.size() != positions.size()) throw std::invalid_argument("Incomplete route");
    std::vector<bool> seen(raw.size());
    std::string result;
    for (auto index : positions) {
        if (index >= raw.size() || seen[index]) throw std::invalid_argument("Invalid route");
        seen[index] = true;
        result += raw[index];
    }
    return result;
}

inline std::vector<size_t> reading_order(std::string const& code) {
    if (code == "z408") {
        std::vector<size_t> order(390);
        std::iota(order.begin(), order.end(), 0);
        return order;
    }
    if (code != "z340") throw std::invalid_argument("Require a solved cipher");
    std::ifstream route("data/solutions/z340-route.tsv");
    std::vector<size_t> order;
    size_t index;
    while (route >> index) order.push_back(index - 1);
    if (!route.eof() || order.size() != 340) throw std::invalid_argument("Malformed route");
    return order;
}

struct Fragment {
    std::string cipher;
    std::string literal;
    std::string aligned;
    std::string conventional;
    int edits{};
};

class Reading {
    std::string symbols;
    std::string text;
    std::string changed;
    std::vector<std::string> insertions;
    size_t end{};

public:
    Reading(std::string signs, std::string raw)
        : symbols(std::move(signs)), text(std::move(raw)), changed(text), insertions(text.size()) {
        if (symbols.size() != text.size() || !std::ranges::all_of(text, uppercase))
            throw std::invalid_argument("Invalid solution");
    }

    void edit(size_t start, std::string_view observed, std::string_view proposed) {
        if (start < end || observed.size() != proposed.size() || observed.empty()
            || observed.front() == '-' || observed.back() == '-')
            throw std::invalid_argument("Invalid edit range");
        auto index = start;
        for (size_t i = 0; i < observed.size(); ++i) {
            if (index >= text.size() || (!uppercase(proposed[i]) && proposed[i] != '-'))
                throw std::invalid_argument("Invalid proposal");
            if (observed[i] == '-') {
                if (proposed[i] == '-') throw std::invalid_argument("Double gap");
                insertions[index] += proposed[i];
            } else {
                if (observed[i] != text[index]) throw std::invalid_argument("Unaligned edit");
                changed[index++] = proposed[i];
            }
        }
        end = index;
    }

    size_t size() const { return symbols.size(); }

    Fragment window(size_t start, size_t width) const {
        if (start > size() || width > size() - start) throw std::out_of_range("Invalid window");
        Fragment f{symbols.substr(start, width), text.substr(start, width), {}, {}};
        for (auto i = start; i < start + width; ++i) {
            if (i > start) {
                f.conventional += insertions[i];
                f.edits += static_cast<int>(insertions[i].size());
            }
            if (changed[i] != '-') f.conventional += changed[i];
            f.aligned += changed[i] == '-' ? text[i] : changed[i];
            f.edits += changed[i] != text[i];
        }
        return f;
    }
};

inline Reading read_solution(std::string const& code) {
    auto route = reading_order(code);
    auto signs = in_order(read_pattern(code).symbols.substr(0, route.size()), route);
    auto decoded = Solution(code).decode(signs);
    std::ifstream archived("data/solutions/" + code + ".txt");
    std::string plain, row;
    while (archived >> row) plain += row;
    std::erase(plain, '\'');
    if (!archived.eof() || decoded != plain.substr(0, route.size()))
        throw std::invalid_argument("Route and key disagree with archived reading");
    Reading result(signs, decoded);
    std::ifstream edits("data/solutions/edits.tsv");
    while (std::getline(edits, row)) {
        std::istringstream stream(row);
        size_t start;
        std::string name, observed, proposed, extra;
        if (!(stream >> name >> start >> observed >> proposed) || (stream >> extra)
            || (name != "z408" && name != "z340") || !start)
            throw std::invalid_argument("Malformed edit");
        if (name == code) result.edit(start - 1, observed, proposed);
    }
    if (!edits.eof()) throw std::runtime_error("Cannot read edits");
    return result;
}
