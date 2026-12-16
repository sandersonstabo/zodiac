#pragma once

#include "../lapses.hpp"

namespace spacing {
using Penalties = std::array<std::optional<unsigned>,26>;

struct Drop {
    unsigned literal;
    Penalties hidden;
};

inline unsigned minimum(std::string_view signs, std::string_view observed) {
    auto cycle = lapses::cycle(signs,observed);
    if (!cycle) throw std::invalid_argument("Impossible sign sequence");
    return cycle->cost;
}

inline std::vector<Drop> evaluate(std::string_view signs, std::string_view text, lapses::Alphabet const& key) {
    if (signs.size() != text.size()) throw std::invalid_argument("Size mismatch");
    lapses::Alphabet groups;
    for (size_t i = 0; i < text.size(); ++i) {
        size_t letter = text[i]-'A';
        if (key.at(letter).find(signs[i]) == std::string::npos)
            throw std::invalid_argument("Key does not decode this character");
        groups[letter].push_back(signs[i]);
    }
    std::array<unsigned,26> baseline{}, used{};
    unsigned initial = 0;
    for (size_t j = 0; j < key.size(); ++j) {
        baseline[j] = minimum(key[j],groups[j]);
        initial += baseline[j];
    }
    std::vector<Drop> records;
    for (size_t i = 0; i < text.size(); ++i) {
        Drop row{initial,{}};
        size_t source = text[i]-'A';
        auto without = groups[source];
        without.erase(used[source],1);
        auto base = initial-baseline[source]+minimum(key[source],without);
        for (size_t j = 0; j < key.size(); ++j) {
            if (key[j].empty()) continue;
            auto stream = j == source ? without : groups[j];
            stream.insert(used[j],1,'\0');
            row.hidden[j] = (j == source ? initial-baseline[source] : base-baseline[j])
                + minimum(key[j],stream);
        }
        if (*row.hidden[source] > initial || initial > *row.hidden[source]+1)
            throw std::logic_error("Suppression cost outside one occurrence");
        records.push_back(row);
        ++used[source];
    }
    return records;
}
}
