#pragma once

#include "reading.hpp"
#include "../planted.hpp"

namespace edits {

struct Sample {
    std::string code, kind;
    size_t i, j;
    Fragment x, y;
};

inline std::vector<Sample> samples(std::string const& code, unsigned random_pairs) {
    auto input = [&] {
        if (code != "z340_printed") return read_solution(code);
        auto signs = read_pattern("z340").symbols;
        return ::Reading(signs, Solution("z340").decode(signs));
    };
    auto source = input();
    std::vector<Sample> cases;
    for (size_t i = 0; i + 45 <= source.size(); ++i)
        cases.push_back({code,"adjacent",i,i+13,source.window(i,13),source.window(i+13,32)});
    std::vector<std::pair<size_t, size_t>> indices;
    for (size_t i = 0; i + 13 <= source.size(); ++i)
        for (size_t j = 0; j + 32 <= source.size(); ++j)
            if (i + 13 < j || j + 32 < i) indices.emplace_back(i,j);
    std::mt19937_64 random(1300321970);
    trials::mix(indices,random);
    for (size_t k = 0; k < std::min<size_t>(random_pairs,indices.size()); ++k) {
        auto [i,j] = indices[k];
        cases.push_back({code,"apart",i,j,source.window(i,13),source.window(j,32)});
    }
    if (code == "z340_printed") return cases;
    size_t id = 0;
    for (auto const& trial : planted::trials_for(source)) {
        cases.push_back({code,"planted",id,0,trial.short_part,trial.long_part});
        auto wrong = trial.long_part;
        wrong.cipher = trial.independent;
        cases.push_back({code,"independent",id++,0,trial.short_part,wrong});
    }
    return cases;
}

inline std::string summarize(Sample const& s, int limit) {
    auto const& x = s.x.cipher;
    auto const& y = s.y.cipher;
    Model model(x,y);
    auto count = [&](std::string const& a, std::string const& b) {
        auto letters = read(a+b);
        auto answer = model.minimum(letters, limit);
        if (answer.changes <= limit) model.witness(letters,answer);
        return std::to_string(answer.changes);
    };
    int links = 0;
    Pattern first(x), second(y);
    for (char c : first.distinct) links += y.find(c) != std::string::npos;
    auto exact = count(s.x.literal,s.y.literal);
    auto conventional = cost(model,align(model,s.x.conventional,0,13,limit),
        align(model,s.y.conventional,13,32,limit),limit,0,true);
    return s.code + "\t" + s.kind + "\t" + std::to_string(s.i+1) + "\t" + std::to_string(s.j+1) + "\t" +
        std::to_string(first.distinct.size()) + "\t" + std::to_string(second.distinct.size()) + "\t" +
        std::to_string(links) + "\t" + count(s.x.literal,std::string(32,'.')) + "\t" +
        count(std::string(13,'.'),s.y.literal) + "\t" + exact + "\t" + (s.code == "z340_printed" ? "NA" : std::to_string(conventional)) + "\n";
}

}
