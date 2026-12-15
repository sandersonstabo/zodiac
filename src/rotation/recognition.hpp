#pragma once

#include "calibration.hpp"
#include "matching.hpp"

namespace misprints {

inline bool reconstructs(std::string_view x, std::string_view y, std::string_view text) {
    if (x.size()+y.size() != text.size()) return false;
    std::array<char,256> key{};
    std::array<std::string,26> letters;
    for (size_t i = 0; i < text.size(); ++i) {
        auto c = i < x.size() ? x[i] : y[i-x.size()];
        auto& decoded = key[static_cast<unsigned char>(c)];
        if (text[i] < 'A' || text[i] > 'Z' || (decoded && decoded != text[i])) return false;
        if (!decoded) letters[text[i]-'A'] += c;
        decoded = text[i];
    }
    for (auto const& row : letters)
        if (!rotations_fit(row,x,y)) return false;
    return true;
}

struct Scores {
    int direct, spelling, signs;
    Positions changed;
    int extra;
};

inline Scores evaluate(edits::Model const& spelling, std::string const& x, std::string const& y,
                       std::string const& left, std::string const& right) {
    Full model(x,y,left,right);
    auto text = left+right;
    auto plan = model.optimum();
    auto corrected = model.witness(plan);
    if (!model.valid(plan,corrected) ||
        !reconstructs(corrected.substr(0,x.size()),corrected.substr(x.size()),text))
        throw std::logic_error("Inconsistent sign corrections");
    Positions changed = 0;
    std::array<bool,256> extras{};
    for (unsigned i = 0; i < corrected.size(); ++i) {
        unsigned char c = corrected[i];
        if (c >= 128) extras[c] = true;
        if (corrected[i] != (i < x.size() ? x[i] : y[i-x.size()])) changed |= bit(i);
    }
    int count = std::popcount(changed);
    auto obs = edits::read(text);
    auto cost = spelling.minimum(obs,6);
    if (cost.changes <= 6) spelling.witness(obs,cost);
    auto direct = model.direct();
    if ((cost.changes == 0) != (count == 0) || direct > count ||
        (cost.changes <= 6 && direct > cost.changes))
        throw std::logic_error("Inconsistent distance bounds");
    return {direct,cost.changes,count,changed,int(std::ranges::count(extras,true))};
}

inline std::string columns(Scores const& s) {
    return std::to_string(s.direct) + "\t" + std::to_string(s.spelling) + "\t" +
           std::to_string(s.signs) + "\t" + std::to_string(s.changed) + "\t" + std::to_string(s.extra);
}

inline std::string recognize(edits::Sample const& s) {
    auto const& x = s.x.cipher;
    auto const& y = s.y.cipher;
    edits::Model model(x,y);
    auto ref = evaluate(model,x,y,s.x.literal,s.y.literal);
    auto raw = s.x.literal+s.y.literal;
    auto aligned = s.x.aligned+s.y.aligned;
    int corrections = 0;
    for (unsigned i = 0; i < raw.size(); ++i) corrections += raw[i] != aligned[i];
    std::string other = "-\t-\t-\t-\t-";
    if (s.code != "z340_printed")
        other = columns(corrections ? evaluate(model,x,y,s.x.aligned,s.y.aligned) : ref);
    return s.code + "\t" + s.kind + "\t" + std::to_string(s.i+1) + "\t" + std::to_string(s.j+1) +
           "\t" + std::to_string(corrections) + "\t" + columns(ref) + "\t" + other + "\n";
}

}
