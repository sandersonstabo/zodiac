#include "../src/linkage/evidence.hpp"
#include "../src/pattern.hpp"

#include <cassert>
#include <random>

namespace {
using namespace linkage;

Model example(int n, int span, bool independent) {
    Model m(n, span);
    std::mt19937 rng(139164);
    for (int i = 1; i <= span; ++i) {
        auto& values = m.probabilities[i];
        for (size_t j = 0; j < values.size(); j += n) {
            double sum = 0;
            for (int b = 0; b < n; ++b) {
                values[j + b] = independent && i > 1 ? m.prior(b) : 1 + rng() % 32;
                sum += values[j + b];
            }
            for (int b = 0; b < n; ++b) values[j + b] /= sum;
        }
    }
    m.validate();
    return m;
}

bool close(double a, double b) {
    return std::abs(a - b) <= 1e-10 * (1 + std::abs(a));
}

double forward(std::string const& signs, std::string const& fixed, std::string const& answer, Model const& m) {
    std::vector<double> previous{1};
    int level = 0;
    for (size_t i = 0; i < signs.size(); ++i) {
        auto pos = fixed.find(signs[i]);
        int steps = std::min(level + 1, m.degree - 1);
        std::vector<double> updated(cells(m.base, steps));
        for (size_t state = 0; state < previous.size(); ++state) {
            for (int d = 0; d < m.base; ++d) {
                if (pos != std::string::npos && answer[pos] != 'A' + d) continue;
                size_t v = state * m.base + d;
                auto prob = m.probabilities[level + 1][v];
                if (signs.find(signs[i]) < i) prob /= m.prior(d);
                updated[v % updated.size()] += previous[state] * prob;
            }
        }
        previous = std::move(updated);
        level = steps;
    }
    return std::accumulate(previous.begin(), previous.end(), 0.0);
}

void exhaustive(std::string const& signs, std::string const& hidden, Model const& m, Tensor const& got) {
    auto ids = std::string(signature) + hidden;
    for (size_t k = 0; k < got.size; ++k) {
        auto word = decode(k, m.base, 5);
        double truth = 0;
        for (size_t j = 0; j < cells(m.base, hidden.size()); ++j)
            truth += forward(signs, ids, word + decode(j, m.base, hidden.size()), m);
        assert(close(truth, got.data[k]));
    }
}
}

int main() {
    auto x = read_pattern("z13").symbols;
    auto y = read_pattern("z32").symbols;
    for (int degree = 1; degree <= 5; ++degree) {
        for (bool independent : {false, true}) {
            auto m = example(3, degree, independent);
            auto a = short_side(x, m);
            exhaustive(x, "0KN", m, a);
            if (degree > 3) continue;
            auto b = long_side(y, m);
            exhaustive(y, "C9O", m, b);
            auto massA = a.normalize(), massB = b.normalize();
            auto base = ratio(a, b, m);
            for (auto c : signature) {
                auto u = marginal(a, c, 3);
                double sum = u.normalize();
                assert(close(sum, 1));
                for (size_t i = 0; i < u.size; ++i) {
                    double expected = 0;
                    for (char t : std::string("ABC")) {
                        auto chars = decode(i, 3, 4);
                        chars.insert(signature.find(c), 1, t);
                        size_t id = 0;
                        for (auto k : chars) id = 3 * id + (k - 'A');
                        expected += a.data[id];
                    }
                    assert(close(u.data[i], expected));
                }
            }
            density(a, m);
            auto stats = summarize(a, b, m.base);
            assert(close(base, std::accumulate(stats.weights.begin(), stats.weights.end(), 0.0)));
            auto labels = permutations();
            auto observed = permute(a, b, m.base);
            for (size_t i = 0; i < labels.size(); ++i) {
                double expected = 0;
                for (size_t j = 0; j < b.size; ++j) {
                    auto letters = decode(j, m.base, 5);
                    size_t k = 0;
                    for (char c : labels[i]) k = k * m.base + letters[signature.find(c)] - 'A';
                    expected += a.data[k] * b.data[j];
                }
                assert(close(expected, observed[i]));
                if (labels[i] == signature) assert(close(observed[i], base));
                if (independent || degree == 1) {
                    assert(close(massA, 1) && close(massB, 1));
                    assert(close(observed[i], 1));
                }
            }
        }
    }
}
