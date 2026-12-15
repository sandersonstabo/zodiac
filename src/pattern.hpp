#pragma once

#include <algorithm>
#include <cstddef>
#include <fstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

inline bool uppercase(char letter) {
    return letter >= 'A' && letter <= 'Z';
}

struct Pattern {
    std::string symbols;
    std::vector<std::pair<size_t, size_t>> equalities;
    std::string distinct;

    explicit Pattern(std::string_view text) {
        for (char sign : text) {
            if (sign == '\n' || sign == '\r') continue;
            if (sign < '!' || sign > '~') throw std::invalid_argument("Invalid ciphertext sign");
            auto first = symbols.find(sign);
            if (first == std::string::npos) distinct += sign;
            else equalities.emplace_back(first, symbols.size());
            symbols += sign;
        }
        if (symbols.empty()) throw std::invalid_argument("Empty ciphertext");
    }

    bool matches(std::string_view window) const {
        return window.size() == symbols.size() && std::ranges::all_of(equalities, [&](auto pair) {
            return window[pair.first] == window[pair.second];
        });
    }
};

inline Pattern read_pattern(std::string const& name) {
    std::ifstream input("data/raw/" + name + ".txt");
    if (!input) throw std::runtime_error("Missing ciphertext " + name);
    return Pattern(std::string(std::istreambuf_iterator<char>(input), {}));
}
