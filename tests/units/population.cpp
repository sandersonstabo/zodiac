#include "../../src/units/inventory.hpp"
#include "../../src/rotation/edits.hpp"
#include <cassert>
#include <random>

using namespace units;

bool substitution(std::string const& signs, std::string const& text) {
    std::array<char,128> assignments{};
    for (unsigned i = 0; i < signs.size(); ++i) {
        if (text[i] == '.') continue;
        auto& c = assignments.at(signs[i]);
        if (c && c != text[i]) return false;
        c = text[i];
    }
    return true;
}

std::pair<Support,Support> solve(Layout const& layout, std::string const& reading, edits::Model const& solver) {
    Support direct, rotation;
    for (unsigned o = 0; o < 2; ++o) {
        auto const& items = layout.positions[o];
        for (unsigned i = 0; i < items.size(); ++i) {
            auto text = reading + items[i].text;
            if (!substitution(layout.x+layout.y,text)) continue;
            direct.orders[o].set(i);
            auto observations = edits::read(text);
            auto result = solver.minimum(observations,0);
            if (result.changes) continue;
            auto completed = solver.witness(observations,result);
            assert(substitution(layout.x+layout.y,completed));
            rotation.orders[o].set(i);
        }
    }
    return {direct,rotation};
}

void enumerate(Layout const& layout, std::string const& all) {
    Tables tables(layout);
    edits::Model solver(layout.x,layout.y);
    Population space(tables,all.size());
    Census plain, cyclic;
    std::string text(layout.x.size(),'A');
    auto enumerate_one = [&](auto& self, unsigned d) -> void {
        if (d < layout.old.size()) {
            for (char letter : all) {
                for (unsigned i = 0; i < text.size(); ++i)
                    if (layout.x[i] == layout.old[d]) text[i] = letter;
                self(self,d+1);
            }
            return;
        }
        auto expected = solve(layout,text,solver);
        assert(expected == tables.evaluate(text));
        plain.add(expected.first,1);
        if (!solver.minimum(edits::read(text),0).changes) cyclic.add(expected.second,1);
        else assert(expected.second.empty());
    };
    enumerate_one(enumerate_one,0);
    assert(space.direct() == plain);
    assert(space.rotation() == cyclic);
}

int main() {
    enumerate(Layout("ABABCD","EFHDEFAIJBCK","ABA","BC"),"ABCXY");
    enumerate(Layout("BACDBC","BEFBAGCHIE","BA","AB"),"ABCD");
    auto layout = actual();
    Tables tables(layout);
    edits::Model solver(layout.x,layout.y);
    std::mt19937 random(19700626);
    for (unsigned test = 0; test < 300; ++test) {
        std::string text = layout.x;
        for (char sign : layout.old) {
            char letter = 'A'+random()%26;
            for (unsigned i = 0; i < text.size(); ++i)
                if (layout.x[i] == sign) text[i] = letter;
        }
        assert(tables.evaluate(text) == solve(layout,text,solver));
    }
}
