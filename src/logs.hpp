#pragma once

#include "factors.hpp"
#include "language.hpp"

namespace language {
struct Logs {
    static constexpr int scale = 100000;
    std::array<std::vector<int>, 6> table;

    Logs(Model const& english, Model const& author, double mix = 0.25) {
        if (mix < 0 || mix > 1) throw std::invalid_argument("Invalid model weight");
        for (int n = 1; n <= 5; ++n) {
            auto& level = table[n];
            level.resize(factors::power[n]);
            #pragma omp parallel for schedule(static)
            for (int i = 0; i < factors::power[n]; ++i) {
                std::array<char, 5> text;
                int code = i;
                for (int k = n - 1; k >= 0; --k) {
                    text[k] = 'A' + code % 26;
                    code /= 26;
                }
                std::string_view context(text.data(), n - 1);
                char next = text[n - 1];
                auto p = (1 - mix) * english.probability(context, next) + mix * author.probability(context, next);
                level[i] = static_cast<int>(std::round(scale * std::log(p)));
            }
        }
    }

    int const* data(size_t n) const {
        return table.at(n).data();
    }

    int score(std::string_view text) const {
        int total = 0, prefix = 0;
        for (size_t i = 0; i < text.size(); ++i) {
            if (text[i] < 'A' || text[i] > 'Z') throw std::invalid_argument("Unknown letter");
            prefix = prefix % factors::power[4] * 26 + (text[i] - 'A');
            total += table[std::min(i + 1, size_t{5})][prefix];
        }
        return total;
    }
};
}
