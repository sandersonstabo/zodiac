#pragma once

#include "../reading.hpp"
#include "../rotation.hpp"
#include <optional>
#include <sstream>

namespace exhaustive {
constexpr int width = 13;

using Sequence = std::array<unsigned char, width>;

inline std::string labels(std::string_view cipher) {
    std::array<char, 128> rename{};
    char next = 'A';
    std::string result;
    for (unsigned char sign : cipher) {
        char& target = rename.at(sign);
        if (!target) target = next++;
        result += target;
    }
    return result;
}

inline std::optional<unsigned> encrypt(std::string_view text, Letters const& capacity, Sequence& code) {
    if (text.size() != width) throw std::invalid_argument("Wrong passage width");
    std::array<unsigned, 26> position{};
    std::array<unsigned char, 26 * width> indices{};
    unsigned char next = 0;
    for (int i = 0; i < width; ++i) {
        unsigned letter = text[i] - 'A';
        unsigned count = capacity.at(letter);
        if (!count) return std::nullopt;
        unsigned index = letter * width + position[letter];
        unsigned char& id = indices[index];
        if (!id) id = ++next;
        code[i] = id - 1;
        if (++position[letter] == count) position[letter] = 0;
    }
    return next;
}

inline std::string encode(Sequence const& code) {
    std::string value;
    for (auto id : code) value += 'A' + id;
    return value;
}

inline bool multiplicities(Sequence const& code) {
    std::array<unsigned, width> sizes{};
    for (unsigned id : code) ++sizes.at(id);
    return std::ranges::count(sizes, 3) == 1 && std::ranges::count(sizes, 2) == 3 &&
           std::ranges::count(sizes, 1) == 4;
}

inline bool spaced(Sequence const& code) {
    return code[4] == code[6] && code[6] == code[8];
}

inline std::string hidden(std::string_view text, std::string_view code, unsigned n) {
    if (text.size() != code.size()) throw std::invalid_argument("Mismatched passage lengths");
    auto distinct = Pattern(code).distinct;
    if (distinct.size() < n) throw std::invalid_argument("Too few signs to hide");
    std::stable_partition(distinct.begin(), distinct.end(),
        [&](char c) { return std::ranges::count(code, c) > 1; });
    distinct.resize(n);
    std::string revealed(text);
    for (size_t i = 0; i < text.size(); ++i) {
        if (distinct.find(code[i]) != std::string::npos) revealed[i] = '.';
    }
    return revealed;
}

struct Sample {
    std::string source, profile;
    size_t document, start;
    std::string code, shown, literal;

    static Sample of(std::string const& row) {
        std::istringstream in(row);
        Sample sample;
        std::string extra;
        if (!(in >> sample.source >> sample.profile >> sample.document >> sample.start >>
            sample.code >> sample.shown >> sample.literal) || in >> extra ||
            sample.code.size() != width || sample.shown.size() != width || sample.literal.size() != width ||
            !std::ranges::all_of(sample.literal, uppercase) || !Pattern(sample.code).matches(sample.literal))
            throw std::invalid_argument("Invalid control");
        for (int i = 0; i < width; ++i) {
            if (sample.shown[i] != '.' && sample.shown[i] != sample.literal[i])
                throw std::invalid_argument("Revealed letter disagrees with passage");
        }
        return sample;
    }

    void print(std::ostream& out) const {
        out << source << '\t' << profile << '\t' << document << '\t' << start << '\t' << code
            << '\t' << shown << '\t' << literal << '\n';
    }
};
}
