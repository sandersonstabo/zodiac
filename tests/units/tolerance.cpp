#include "../../src/units/tolerance.hpp"
#include "../../src/rotation/edits.hpp"
#include <cassert>

using namespace units;

using Totals = std::array<std::array<Quantity,3>,14>;

Totals enumerate(Layout const& layout, std::string const& alphabet, int max) {
    edits::Model solver(layout.x,layout.y);
    edits::Bits fixed = edits::single(layout.x.size())-1;
    Totals expected{};
    std::string word(layout.x.size(),'.');
    auto visit = [&](auto& self, unsigned d) -> void {
        if (d < layout.old.size()) {
            for (char c : alphabet) {
                for (unsigned j = 0; j < word.size(); ++j)
                    if (layout.x[j] == layout.old[d]) word[j] = c;
                self(self,d+1);
            }
            return;
        }
        if (solver.minimum(edits::read(word),0).changes) return;
        int any = 14;
        for (unsigned order = 0; order < 2; ++order) {
            int best = max+1;
            for (auto const& trial : layout.positions[order]) {
                auto observations = edits::read(word + trial.text);
                auto exact = solver.minimum(observations,best-1,fixed);
                if (exact.changes < best) {
                    solver.witness(observations,exact);
                    best = exact.changes;
                    if (!best) break;
                }
            }
            any = std::min(any,best);
            for (int k = best; k <= max; ++k) ++expected[k][order];
        }
        for (int k = any; k <= max; ++k) ++expected[k][2];
    };
    visit(visit,0);
    return expected;
}

void check(Layout const& layout, std::string const& alphabet, int max) {
    Forms conditions(layout);
    auto totals = enumerate(layout,alphabet,max);
    for (int k = 0; k <= max; ++k) {
        std::vector<Family> combined;
        for (unsigned j = 0; j < 2; ++j) {
            auto allowed = conditions.generate(j,k).retained;
            assert(union_count(layout,conditions,allowed,alphabet.size()) == totals[k][j]);
            combined.insert(combined.end(),allowed.begin(),allowed.end());
        }
        assert(union_count(layout,conditions,combined,alphabet.size()) == totals[k][2]);
    }
}

int main() {
    check(Layout("ABABCD","EFHDEFAIJBCK","ABA","BC"),"ABCXY",5);
    check(Layout("BACDBC","BEFBAGCHIE","BA","AB"),"ABCD",4);
    check(Layout("ACDEBACB","XAYYZEBTDFXQ","CAB","CBDA"),"ABCDXY",3);
    auto layout = actual();
    Forms conditions(layout);
    auto counts = Population(Tables(layout)).rotation();
    std::vector<Family> together;
    for (unsigned j = 0; j < 2; ++j) {
        auto rules = conditions.generate(j,0).retained;
        Quantity excluded = 0;
        for (unsigned i = 0; i <= capacity; ++i)
            excluded += j ? counts.lengths[i][0] : counts.lengths[0][i];
        assert(union_count(layout,conditions,rules)+excluded == counts.total());
        together.insert(together.end(),rules.begin(),rules.end());
    }
    assert(union_count(layout,conditions,together)+counts.lengths[0][0] == counts.total());
}
