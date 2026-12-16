#pragma once

#include <array>
#include <bit>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace attestation {
using Mask = uint32_t;

constexpr Mask letter(char c) {
    return Mask(1) << (c - 'A');
}

constexpr Mask letters(std::string_view text) {
    Mask bits = 0;
    for (auto c : text) bits |= letter(c);
    return bits;
}

inline constexpr Mask alphabet = letters("ABCDEFGHIJKLMNOPQRSTUVWXYZ");
inline constexpr Mask observed = letters("ABCDEFGHILMNOPRSTUVWY");
inline constexpr Mask choices = letters("GJKMQVXZ");
inline constexpr Mask common = letters("EILORST");
inline constexpr std::array<size_t,8> sites{0,2,4,5,1,3,7,9};

enum class Phrase { Single, Double };

struct Limits {
    Phrase form;
    bool expanded;
    bool extend;

    constexpr Mask pool() const {
        auto omit = form == Phrase::Single ? letters("ADCH") : letters("NCDH");
        return (expanded ? alphabet : observed) & ~omit;
    }

    constexpr Mask high() const {
        return form == Phrase::Single ? common | letter('N') : common;
    }

    constexpr char last() const { return form == Phrase::Single ? 'N' : 'R'; }

    constexpr Mask replacements(Mask used) const {
        return form == Phrase::Single ? letter('A') : (choices & pool() & ~used);
    }

    constexpr Mask accept(std::string_view x) const {
        if (x.size() != 13 || x[0] != 'O' || x[11] != 'O' || x[7] != last() || x[12] != last()
            || x[2] != x[10] || x[4] != x[6] || x[4] != x[8]
            || (form == Phrase::Double && x[9] != 'W')) return 0;
        Mask used = 0;
        for (size_t i = 0; i < sites.size(); ++i) {
            char c = x[sites[i]];
            if (c < 'A' || c > 'Z') return 0;
            auto bit = letter(c);
            if ((used & bit) || !((i < (extend ? 4u : 3u) ? high() : pool()) & bit)) return 0;
            used |= bit;
        }
        return replacements(used);
    }
};

inline constexpr std::array<Limits,8> rules{{
    {Phrase::Single,false,false},{Phrase::Single,false,true},
    {Phrase::Single,true,false},{Phrase::Single,true,true},
    {Phrase::Double,false,false},{Phrase::Double,false,true},
    {Phrase::Double,true,false},{Phrase::Double,true,true}
}};

template<class F> void eachLetter(Mask bits, F visit) {
    for (; bits; bits &= bits-1) visit(char('A'+std::countr_zero(bits)));
}

inline std::string symbols(Mask bits) {
    std::string s;
    eachLetter(bits,[&](char c){ s += c; });
    return s;
}

template<class F> void readings(Phrase form, F visit) {
    Limits r{form,true,false};
    std::string x = "O..........O.";
    x[7] = x[12] = r.last();
    if (form == Phrase::Double) x[9] = 'W';
    auto generate = [&](auto&& self, size_t i, Mask used) -> void {
        if (i == sites.size()) {
            x[6] = x[8] = x[4];
            x[10] = x[2];
            if (r.replacements(used)) visit(x);
            return;
        }
        if (i == 0 || i == 6 || (i == 7 && form == Phrase::Double)) {
            self(self,i+1,used);
            return;
        }
        eachLetter((i < 3 ? r.high() : r.pool()) & ~used,[&](char c) {
            x[sites[i]] = c;
            self(self,i+1,used | letter(c));
        });
    };
    generate(generate,0,letter('O') | letter(r.last()) | (form == Phrase::Double ? letter('W') : 0));
}

inline std::string label(Phrase form) {
    return form == Phrase::Single ? "one" : "two";
}
}
