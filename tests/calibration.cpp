#include "../src/linkage/calibration.hpp"

#include <cassert>

namespace {

void compare(int base, int degree) {
    using namespace linkage;
    Model m(base,degree);
    std::mt19937_64 gen(74831);
    for (int i = 1; i <= degree; ++i) {
        auto& table = m.probabilities[i];
        for (size_t j = 0; j < table.size(); j+=base) {
            double sum = 0;
            for (int k = 0; k < base; ++k) sum += table[j+k] = 1 + gen()%17;
            for (int k = 0; k < base; ++k) table[j+k] /= sum;
        }
    }
    m.validate();
    auto x = read_pattern("z13").symbols;
    auto y = read_pattern("z32").symbols;
    auto table = Strategy(x,signature,m).compute(x,std::string(signature),m);
    table.normalize();
    density(table,m);
    Alignments views(table,base);
    auto names = batches(y,19690731);
    auto sorted = names;
    std::ranges::sort(sorted);
    assert(sorted == triples(y));
    std::vector<double> scores, varied;
    Comparison data;
    int pilot = 16, cutoff = 41, decision = 0;
    double norm = 0;
    for (auto const& labels : names) {
        auto plan = Strategy(y,labels,m);
        auto output = plan.compute(y,labels,m);
        norm = output.normalize();
        auto votes = views.evaluate(output);
        if (!decision) {
            data.observe(votes,pilot,norm,plan.order.work);
            if (data.resolved(pilot,cutoff,names.size())) decision = data.full.groups;
        }
        for (size_t i = 0; i < assignments.size(); ++i) {
            double r = 0;
            for (auto const& row : votes) r += row[i];
            scores.push_back(r);
            varied.push_back(votes[4][i]+votes[5][i]);
        }
    }
    auto verify = [&](Rank const& r, std::vector<double> const& full) {
        auto n = [&](size_t n) {
            return std::count_if(full.begin(),full.begin()+n*6,[&](double s){return s >= full[0];});
        };
        assert(r.truth == full[0] && r.same_sites+1 == n(1));
        assert(r.rivals+1 == n(decision));
        auto expected = n(1) + (n(pilot+1)-n(1))*(names.size()-1)/double(pilot);
        assert(std::abs(r.estimate(names.size())-expected) < 1e-10);
        if (&r == &data.full) assert((r.rivals+1 <= cutoff) == (n(names.size()) <= cutoff));
    };
    verify(data.full,scores);
    verify(data.diverse,varied);
}

void simd() {
    using namespace linkage;
    std::mt19937_64 rng(6548713);
    std::array<std::array<double,26*26>,8> rows;
    std::array<Axis,8> axes;
    for (size_t i = 0; i < rows.size(); ++i) {
        for (auto& d : rows[i]) d = (1+rng()%19)/20.;
        axes[i] = {rows[i].data(),26};
    }
    for (int n = 0; n < 5; ++n)
        for (int v = 1; v < 5; ++v) {
            std::array<double,26> actual{};
            if (!packed(actual.data(),axes.data(),n,axes.data()+4,v)) continue;
            for (int j = 0; j < 26; ++j) {
                long double expectation = 0;
                for (int k = 0; k < 26; ++k) {
                    long double term = 1.0;
                    for (int i = 0; i < n; ++i) term *= rows[i][26*k];
                    for (int i = 0; i < v; ++i) term *= rows[4+i][26*k+j];
                    expectation += term;
                }
                assert(std::abs(double(expectation)-actual[j]) < 1e-12);
            }
        }
}

}

int main() {
    compare(2,2);
    compare(3,3);
    simd();
}
