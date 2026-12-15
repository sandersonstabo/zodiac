#include "../src/linkage/relocate.hpp"
#include "../src/pattern.hpp"

#include <cassert>
#include <random>

int main() {
    using namespace linkage;
    auto y = read_pattern("z32").symbols;
    Model m(2, 3);
    std::mt19937 rng(19231);
    for (auto& level : m.probabilities)
        for (size_t k = 0; k < level.size(); k += 2) {
            double p = (1 + rng() % 20) / 21.0;
            level[k] = p;
            level[k + 1] = 1 - p;
        }
    m.validate();
    auto x = short_side(read_pattern("z13").symbols, m);
    x.normalize();
    density(x, m);
    Alignments variations(x, m.base);
    auto sets = triples(y);
    auto truth = long_side(y, m);
    auto total = truth.normalize();
    for (size_t i = 0; i < sets.size(); i += 7) {
        auto const& names = sets[i];
        auto plan = Strategy(y, names, m);
        auto found = plan.compute(y, names, m);
        auto other = plan;
        other.sliced = names[i % names.size()];
        auto sliced = other.compute(y, names, m);
        for (size_t j = 0; j < found.size; ++j) assert(std::abs(found.data[j] - sliced.data[j]) < 1e-12);
        assert(std::abs(total - found.normalize()) < 1e-12);
        auto votes = variations.evaluate(found);
        for (size_t j = 0; j < assignments.size(); ++j) {
            std::string reordered = names.substr(0, 2);
            for (int k : assignments[j]) reordered += names[2 + k];
            auto exact = plan.compute(y, reordered, m);
            exact.normalize();
            exact.axes = signature;
            auto control = summarize(x, exact, m.base);
            for (int count = 1; count <= 5; ++count)
                assert(std::abs(control.weights[count] - votes[count][j]) < 1e-12);
        }
    }
    auto direct = Strategy(y, signature, m).compute(y, std::string(signature), m);
    direct.normalize();
    for (size_t i = 0; i < truth.size; ++i) assert(std::abs(truth.data[i] - direct.data[i]) < 1e-12);
}
