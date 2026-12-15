#pragma once

#include "coupling.hpp"
#include "trials.hpp"

namespace planted {
struct Trial {
    Fragment short_part;
    Fragment long_part;
    std::string corrupted;
    std::string independent;
    unsigned bit;
};

inline std::vector<Trial> trials_for(Reading const& text) {
    std::mt19937_64 random(20261215 + 13);
    std::vector<std::pair<size_t, std::string>> starts;
    for (size_t i = 0; i + 13 <= text.size(); ++i) {
        auto f = text.window(i, 13);
        if (auto cipher = trials::plant(f.literal, random)) starts.emplace_back(i, *cipher);
    }
    std::vector<Trial> trials;
    for (auto const& [i, cipher] : starts) {
        auto x = text.window(i, 13);
        x.cipher = cipher;
        auto signature = trials::signature(x.cipher, x.literal);
        std::vector<size_t> choices;
        for (size_t j = 0; j + 32 <= text.size(); ++j)
            if (i + 13 <= j || j + 32 <= i) choices.push_back(j);
        trials::mix(choices, random);
        for (auto j : choices) {
            auto y = text.window(j, 32);
            auto right = trials::plant(y.literal, random, signature);
            if (!right) continue;
            y.cipher = *right;
            auto slot = random() % 5;
            auto index = y.cipher.find(coupling::shared[slot]);
            std::vector<size_t> swaps;
            for (size_t k = 0; k < y.cipher.size(); ++k) {
                char c = y.cipher[k];
                if (coupling::shared.find(c) == std::string_view::npos && y.literal[k] != y.literal[index]
                    && std::ranges::count(y.cipher, c) == 1) swaps.push_back(k);
            }
            if (swaps.empty()) continue;
            auto corrupted = y.cipher;
            std::swap(corrupted[index], corrupted[swaps[random() % swaps.size()]]);
            auto independent = trials::plant(y.literal, random).value();
            trials.push_back({x, y, corrupted, independent, 1U << slot});
            break;
        }
    }
    return trials;
}
}
