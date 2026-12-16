#pragma once

#include "spelling.hpp"

#include <filesystem>
#include <fstream>

namespace runs {
inline std::array<Alphabet, 3> counts(std::filesystem::path const& source) {
    std::array<Alphabet, 3> result{};
    result[0].fill(1);
    for (size_t p = 1; p < labels.size(); ++p) {
        std::ifstream input(source / (Text(labels[p]) + "-key.tsv"));
        Text line;
        std::set<char> seen;
        while (std::getline(input, line)) {
            if (line.size() != 3 || line[1] != '\t' || !seen.insert(line[0]).second)
                throw std::invalid_argument("Key table");
            ++result[p][symbol(line[2])];
        }
        if (!input.eof() || seen.empty()) throw std::invalid_argument("Missing key");
    }
    return result;
}

inline Text kind(Text const& name) {
    if (name == "z408" || name == "z340" || name == "game" || name == "essay" || name == "mikado" ||
        name == "goldbug") return name;
    if (name.starts_with("savoy")) return "plays";
    if (name.starts_with("poe")) return "stories";
    if (name.starts_with("1969")) return "earlier";
    if (name.starts_with("197")) return "later";
    throw std::invalid_argument("Unrecognized work " + name);
}

}
