#pragma once

#include "alignment.hpp"
#include "clues.hpp"

namespace strip {
struct Layout {
    std::string x;
    std::string y;
    std::string slots;
    std::string aligned;
    std::string folded;
    std::string linked;
    std::string merged;

    Layout(std::string const& a, std::string const& b, int shift)
        : x(a), y(b), slots(alignment::project(b, alignment::Keep::single)), aligned(rotate(a, shift)) {
        auto upper = std::ranges::count_if(y.substr(0, 17), [&](char c) { return slots.find(c) != std::string::npos; });
        if (x.size() != 13 || slots.size() != 26 || y.size() != 32 || upper != 13)
            throw std::invalid_argument("Wrong grid dimensions");
        std::string canonical = x;
        auto merge = [&](char first, char second) {
            char before = canonical.at(x.find(first)), after = canonical.at(x.find(second));
            std::replace(canonical.begin(), canonical.end(), before, after);
        };
        for (size_t i = 0; i < slots.size(); ++i)
            if (x.find(slots[i]) != std::string_view::npos) merge(slots[i], aligned[i % 13]);
        merged = canonical;
        auto band = rotate(canonical, shift);
        for (auto sign : y) {
            auto where = slots.find(sign);
            if (where == std::string::npos) {
                if (x.find(sign) != std::string::npos || (sign >= 'a' && sign <= 'm'))
                    throw std::invalid_argument("A repeated sign collides with a column");
                folded += sign;
                linked += sign;
            } else {
                folded += char('a' + where % 13);
                linked += band[where % 13];
            }
        }
    }

    static std::string rotate(std::string word, int shift) {
        if (shift < 0 || shift >= static_cast<int>(word.size())) throw std::invalid_argument("Bad rotation");
        std::rotate(word.begin(), word.begin() + shift, word.end());
        return word;
    }
};

inline std::vector<size_t> offsets(std::string_view x, std::string_view singles, char omitted) {
    std::vector<size_t> result;
    int best = -1;
    for (size_t start = 0; start < x.size(); ++start) {
        int score = 0;
        for (size_t i = 0; i < singles.size(); ++i)
            if (singles[i] != omitted && x[(i + start) % x.size()] == singles[i]) ++score;
        if (score > best) {
            result.clear();
            best = score;
        }
        if (score == best) result.push_back(start);
    }
    return result;
}

inline history::Strings alphabets(std::string_view singletons) {
    if (singletons.size() != 26) throw std::invalid_argument("Need two 13-symbol rows");
    history::Strings orders;
    for (int column = 0; column < 13; ++column) {
        for (int direction : {-1, 1}) {
            for (int row = 0; row < 2; ++row) {
                for (bool down : {false, true}) {
                    std::string alphabet;
                    for (int j = 0; j < 26; ++j) {
                        int r = (row + (down ? j % 2 : j / 13)) % 2;
                        int c = (13 + column + direction * (down ? j / 2 : j % 13)) % 13;
                        alphabet += singletons[r * 13 + c];
                    }
                    orders.insert(alphabet);
                }
            }
        }
    }
    return orders;
}

inline std::string translate(std::string_view x, std::string_view labels, std::string_view alphabet) {
    if (labels.size() != 5 || alphabet.size() != 26) throw std::invalid_argument("Bad alphabet size");
    std::string output;
    for (char sign : x) {
        auto index = coupling::shared.find(sign);
        if (index == std::string_view::npos) {
            auto variable = std::string_view("0NK").find(sign);
            if (variable == std::string_view::npos) throw std::invalid_argument("Unexpected sign");
            output += char('0' + variable);
        } else {
            auto value = alphabet.find(labels[index]);
            if (value == std::string_view::npos) throw std::invalid_argument("Missing label");
            output += char('A' + value);
        }
    }
    return output;
}

inline int minimum(Repeats const& repeats, std::string text) {
    std::replace(text.begin(), text.end(), '.', char(0));
    return repeats.with_gap(text);
}
}
