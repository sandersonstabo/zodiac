#pragma once

#include "../language.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <numeric>

namespace linkage {
inline size_t cells(int n, int width) {
    size_t count = 1;
    for (int i = 0; i < width; ++i) {
        if (count > SIZE_MAX / n) throw std::overflow_error("Tensor too large");
        count *= n;
    }
    return count;
}

struct Model {
    int base, degree;
    std::vector<std::vector<double>> probabilities;

    Model(int letters, int span) : base(letters), degree(span), probabilities(span + 1) {
        if (base < 2 || base > 26 || span < 1 || span > 5) throw std::invalid_argument("Invalid model dimensions");
        for (int k = 1; k <= span; ++k) probabilities[k].resize(cells(base, k));
    }

    Model(language::Model const& general, language::Model const& author, int span, double mix)
        : Model(26, span) {
        if (mix < 0 || mix > 1) throw std::invalid_argument("Bad mix");
        for (int k = 1; k <= span; ++k) {
            auto& data = probabilities[k];
            #pragma omp parallel for schedule(static)
            for (size_t i = 0; i < data.size(); ++i) {
                auto id = i;
                std::array<char, 5> letters{};
                for (int j = k - 1; j >= 0; --j) {
                    letters[j] = 'A' + id % 26;
                    id /= 26;
                }
                std::string_view prefix(letters.data(), k - 1);
                char c = letters[k - 1];
                data[i] = (1 - mix) * general.probability(prefix, c) + mix * author.probability(prefix, c);
            }
        }
        validate();
    }

    void validate() const {
        for (int k = 1; k <= degree; ++k) {
            auto const& p = probabilities[k];
            if (p.size() != cells(base, k)) throw std::logic_error("Wrong table size");
            for (size_t i = 0; i < p.size(); i += base) {
                double sum = 0;
                for (int j = 0; j < base; ++j) {
                    if (!(p[i + j] > 0)) throw std::invalid_argument("Nonpositive probability");
                    sum += p[i + j];
                }
                if (std::abs(sum - 1) > 1e-10) throw std::invalid_argument("Probabilities must sum to one");
            }
        }
    }

    double prior(int label) const {
        return probabilities[1][label];
    }
};

inline Model model(language::Path const& input, std::string const& reference, int span) {
    language::Sources docs(input);
    if (reference == "books") docs.train = language::general(input);
    else if (reference != "brown") throw std::invalid_argument("Expected brown or books");
    language::Model general(docs.train), early(docs.letters);
    return Model(general, early, span, 0.25);
}
}
