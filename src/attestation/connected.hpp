#pragma once

#include "../rotation.hpp"
#include "readings.hpp"
#include <array>
#include <string>
#include <string_view>

namespace attestation {
struct Connected {
    std::string text;
    std::string projection;
    std::array<std::array<bool,8>,26> failures{};
    Mask base = 0;

    Connected(Pattern const& x, Pattern const& y, std::string const& reading): text(reading) {
        if (x.symbols != "AENz0K0M0[NAM" || y.symbols != "C9J|#Ok[AMf8?ORTGX6FDVj%HCELzPW9")
            throw std::invalid_argument("Expected the canonical signs");
        if (!y.matches(text) || !std::ranges::all_of(text,uppercase))
            throw std::invalid_argument("Invalid complete reading");
        std::array<std::string,26> groups;
        for (char s : y.distinct) groups[text[y.symbols.find(s)]-'A'] += s;
        for (char s : x.symbols) {
            auto i = y.symbols.find(s);
            projection += i == std::string::npos ? '?' : text[i];
        }
        for (size_t i = 0; i < groups.size(); ++i) {
            for (size_t bits = 0; bits < 8; ++bits) {
                auto group = groups[i];
                for (size_t j = 0; j < 3; ++j)
                    if (bits & (1u << j)) group += "N0K"[j];
                failures[i][bits] = !rotations_fit(group,x.symbols,y.symbols);
            }
            base |= Mask(failures[i][0]) << i;
        }
    }

    Mask failed(char n, char zero, char k) const {
        auto mask = base;
        for (char c : {n,zero,k}) {
            auto bits = (n == c) + 2*(zero == c) + 4*(k == c);
            mask = (mask & ~letter(c)) | (Mask(failures[c-'A'][bits]) << (c-'A'));
        }
        return mask;
    }

    std::string complete(char n, char zero, char k) const {
        auto x = projection;
        x[2] = x[10] = n;
        x[4] = x[6] = x[8] = zero;
        x[5] = k;
        return x;
    }

    std::string links(std::string_view x) const {
        std::string result;
        for (auto [i,c] : std::array<std::pair<size_t,char>,4>{{{0,'C'},{2,'L'},{4,'P'},{5,'W'}}})
            if (x[i] == text[i+25]) result += c;
        return result.empty() ? "-" : result;
    }
};
}
