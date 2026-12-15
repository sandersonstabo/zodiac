#pragma once

#include "../keys.hpp"
#include <span>

namespace mass {
using Colors = uint32_t;

inline uint64_t falling(unsigned available, unsigned need) {
    if (need > available) return 0;
    uint64_t result = 1;
    while (need--) result *= available--;
    return result;
}

inline uint64_t assignments(std::span<Colors> choices) {
    if (choices.size() > 14) throw std::length_error("Assignment count may exceed 64 bits");
    Colors forced = 0;
    while (!choices.empty()) {
        auto small = std::ranges::min_element(choices,{},[&](Colors row){ return std::popcount(row & ~forced); });
        auto available = *small & ~forced;
        if (!available) return 0;
        if (!std::has_single_bit(available)) break;
        forced |= available;
        std::swap(*small,choices.back());
        choices = choices.first(choices.size()-1);
    }
    if (choices.empty()) return 1;
    Colors any = 0, all = ~forced;
    bool nested = true;
    uint64_t ways = 1;
    std::ranges::sort(choices,{},[&](Colors row){ return std::popcount(row & ~forced); });
    for (size_t i = 0; i < choices.size(); ++i) {
        auto options = choices[i] & ~forced;
        nested &= (any & ~options) == 0;
        any |= options;
        all &= options;
        if (std::popcount(any) <= int(i)) return 0;
        if (nested) ways *= std::popcount(options)-i;
    }
    if (nested) return ways;
    std::vector<uint64_t> filled(1u << choices.size());
    filled.front() = 1;
    for (auto bits = any ^ all; bits; bits &= bits-1) {
        auto color = bits & (0u-bits);
        unsigned rows = 0;
        for (size_t i = 0; i < choices.size(); ++i)
            if (choices[i] & color) rows |= 1u << i;
        for (unsigned set = filled.size()-1; set; --set)
            for (auto row = set & rows; row; row &= row-1)
                filled[set] += filled[set ^ (row & (0u-row))];
    }
    uint64_t total = 0;
    for (unsigned set = 0; set < filled.size(); ++set)
        total += filled[set]*falling(std::popcount(all),choices.size()-std::popcount(set));
    return total;
}

struct Pins {
    std::array<char,128> letters{};

    bool bind(char sign, char letter) {
        if (!uppercase(letter)) throw std::invalid_argument("Expected A-Z");
        auto& old = letters.at(static_cast<unsigned char>(sign));
        if (old && old != letter) return false;
        old = letter;
        return true;
    }

    bool add(std::string_view signs, std::string_view text) {
        if (signs.size() != text.size()) throw std::invalid_argument("Mismatched sign and text lengths");
        for (size_t j = 0; j < signs.size(); ++j)
            if (!bind(signs[j],text[j])) return false;
        return true;
    }

    char operator[](unsigned char sign) const {
        return letters.at(sign);
    }
};

struct Group {
    uint32_t frame;
    uint64_t excludes;
};

struct Form {
    std::vector<Group> groups;
    std::vector<unsigned> excluded;
};

struct Mask {
    std::array<Colors,14> pinned{};
    std::array<Colors,64> required{};
    uint64_t used = 0;
};

class Counter {
    std::string frame, extra;
    unsigned colors;
    Colors palette;
    std::vector<Form> forms;

    Mask locate(Pins const& pin) const {
        auto color = [&](char sign) -> Colors {
            if (!pin[sign]) return 0;
            if (unsigned(pin[sign]-'A') >= colors) throw std::invalid_argument("Letter outside alphabet");
            return 1u << (pin[sign]-'A');
        };
        Mask mask;
        for (size_t i = 0; i < frame.size(); ++i) mask.pinned[i] = color(frame[i]);
        for (size_t j = 0; j < extra.size(); ++j) {
            mask.required[j] = color(extra[j]);
            if (mask.required[j]) mask.used |= uint64_t{1} << j;
        }
        return mask;
    }

    uint64_t labels(Mask const& mask, Form const& form) const {
        std::array<Colors,14> options;
        unsigned n = 0;
        for (auto [group,excludes] : form.groups) {
            Colors fixed = 0;
            for (; group; group &= group-1)
                fixed |= mask.pinned[std::countr_zero(group)];
            if (fixed && !std::has_single_bit(fixed)) return 0;
            auto possible = fixed ? fixed : palette;
            for (auto bad = excludes & mask.used; bad; bad &= bad-1)
                possible &= ~mask.required[std::countr_zero(bad)];
            if (!possible) return 0;
            options[n++] = possible;
        }
        return assignments(std::span(options).first(n));
    }

public:
    Counter(std::string_view x, std::string_view y, std::string fixed, unsigned letters = 26)
        : frame(std::move(fixed)), colors(letters) {
        auto alphabet = Pattern(std::string(x)+std::string(y)).distinct;
        if (!colors || colors > 26 || frame.size() > 14) throw std::invalid_argument("Unsupported dimensions");
        palette = (1u << colors)-1;
        for (size_t i = 0; i < frame.size(); ++i)
            if (alphabet.find(frame[i]) == alphabet.npos || frame.find(frame[i]) != i)
                throw std::invalid_argument("Invalid fixed sign");
        for (char c : alphabet) if (frame.find(c) == frame.npos) extra += c;
        if (extra.size() > 64) throw std::length_error("Too many remaining signs");
        std::vector<uint64_t> blocked(1u << frame.size());
        for (uint32_t bits = 0; bits < blocked.size(); ++bits) {
            auto base = subset(frame,bits);
            if (!rotations_fit(base,x,y)) continue;
            std::string maximal = base;
            for (size_t j = 0; j < extra.size(); ++j) {
                if (rotations_fit(base+extra[j],x,y)) maximal += extra[j];
                else blocked[bits] |= uint64_t{1} << j;
            }
            if (!rotations_fit(maximal,x,y))
                throw std::invalid_argument("Free signs do not vary independently");
        }
        Partitions(frame,x,y).each([&](auto const& parts) {
            if (parts.size() > colors) return;
            Form form;
            form.excluded.resize(extra.size());
            for (auto g : parts) {
                form.groups.push_back({g,blocked[g]});
                for (auto m = blocked[g]; m; m &= m-1) ++form.excluded[std::countr_zero(m)];
            }
            forms.push_back(std::move(form));
        });
    }

    size_t partitions() const { return forms.size(); }

    mpz_class rotation(Pins const& pin) const {
        auto mask = locate(pin);
        mpz_class total = 0;
        for (auto const& form : forms) {
            auto count = labels(mask,form);
            if (!count) continue;
            mpz_class ways;
            mpz_import(ways.get_mpz_t(),1,1,sizeof(count),0,0,&count);
            for (size_t j = 0; j < extra.size(); ++j)
                if (!mask.required[j]) ways *= colors-form.excluded[j];
            total += ways;
        }
        return total;
    }

    mpz_class direct(Pins const& pin) const {
        auto mask = locate(pin);
        unsigned free = extra.size()-std::popcount(mask.used);
        for (size_t i = 0; i < frame.size(); ++i) free += !mask.pinned[i];
        mpz_class ways;
        mpz_ui_pow_ui(ways.get_mpz_t(),colors,free);
        return ways;
    }
};
}
