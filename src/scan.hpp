#pragma once

#include "pattern.hpp"
#include <bit>
#include <cstdint>
#if defined(__AVX512BW__) && defined(__AVX512VBMI2__)
#include <immintrin.h>
#endif

struct Book {
    std::string letters;
    std::vector<char> edge;

    explicit Book(std::string_view text) : letters(text.size(), ' '), edge(text.size() + 1) {
        size_t source = 0;
        size_t target = 0;
        bool after_letter = false;
#if defined(__AVX512BW__) && defined(__AVX512VBMI2__)
        for (; source + 64 <= text.size(); source += 64) {
            auto raw = _mm512_loadu_si512(text.data() + source);
            auto upper = _mm512_and_si512(raw, _mm512_set1_epi8(-33));
            uint64_t keep = _mm512_cmple_epu8_mask(_mm512_sub_epi8(upper, _mm512_set1_epi8('A')), _mm512_set1_epi8(25));
            auto starts = _mm512_maskz_set1_epi8(~((keep << 1) | after_letter), 1);
            _mm512_mask_compressstoreu_epi8(letters.data() + target, keep, upper);
            _mm512_mask_compressstoreu_epi8(edge.data() + target, keep, starts);
            target += std::popcount(keep);
            after_letter = keep >> 63;
        }
#endif
        for (; source < text.size(); ++source) {
            auto c = static_cast<unsigned char>(text[source]) & 0xdf;
            bool keep = c >= 'A' && c <= 'Z';
            if (keep) {
                letters[target] = static_cast<char>(c);
                edge[target++] = !after_letter;
            }
            after_letter = keep;
        }
        letters.resize(target);
        edge.resize(target + 1);
        edge[target] = true;
    }

    template<class Emit>
    void scan(Pattern const& pattern, Emit emit) const {
        auto length = pattern.symbols.size();
        if (letters.size() < length) return;
        auto count = letters.size() - length + 1;
        auto report = [&](size_t offset) {
            emit(offset, bool(edge[offset] && edge[offset + length]), std::string_view(letters).substr(offset, length));
        };
        size_t start = 0;
#if defined(__AVX512BW__) && defined(__AVX512VBMI2__)
        for (; start + 64 <= count; start += 64) {
            auto base = letters.data() + start;
            uint64_t mask = ~uint64_t{0};
            for (auto [a, b] : pattern.equalities) {
                mask &= _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(base + a), _mm512_loadu_si512(base + b));
                if (!mask) break;
            }
            while (mask) {
                report(start + std::countr_zero(mask));
                mask &= mask - 1;
            }
        }
#endif
        for (; start < count; ++start)
            if (pattern.matches(std::string_view(letters).substr(start, length))) report(start);
    }
};
