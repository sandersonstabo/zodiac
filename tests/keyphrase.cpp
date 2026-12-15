#include "../src/keyphrase.hpp"

#include <ranges>
#include <cassert>

int main() {
    auto x = read_pattern("z13").symbols;
    auto y = read_pattern("z32").symbols;
    auto order = phrase::strip(y);
    assert(phrase::strip("ABBCDEFEA") == "CDF");
    assert(phrase::transfer(order,"SUAVITERINMODOFORTITERINRE") == "INTRE");
    auto best = [&](std::string const& guess) {
        auto options = phrase::options(x,guess);
        return std::ranges::min(options | std::views::transform([](auto v) {return v.compare("INTRE");}));
    };
    assert(best("TRANDIDEDIATE") == 0);
    assert(best("TRANDIDEIATE") == 1);
    assert(best("TRXANDIDEDIATE") == 1);
    assert(best("TRCNDIEEDIATE") == 2);
    assert(best("ARANDIDEDIACE") == 2);
    for (int span = 1; span <= 5; ++span) {
        linkage::Model m(3,span);
        for (int k = 1; k <= span; ++k) {
            auto& p = m.probabilities[k];
            for (size_t i = 0; i < p.size(); i += 3) {
                double b = (i+1)%7+1;
                p[i] = 1/(3+b);
                p[i+1] = b/(3+b);
                p[i+2] = 2/(3+b);
            }
        }
        m.validate();
        auto direct = linkage::short_side(x,m);
        for (size_t i = 0; i < direct.size; ++i) {
            auto label = linkage::decode(i,3,5);
            auto q = phrase::evaluate(x,label,m);
            assert(std::abs(direct.data[i]-q.total) < 1e-12);
            assert(phrase::read(x,q.best).compare(label) == 0);
            if (span == 1) assert(std::abs(q.density-1) < 1e-10);
        }
    }
}
