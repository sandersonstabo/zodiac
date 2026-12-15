#include "placements.hpp"
#include "../exhaustive/search.hpp"

#include <iostream>

namespace units {
struct Selection {
    Tables const& tables;
    exhaustive::Top records;

    uint32_t limit() const { return records.limit(); }

    void visit(uint32_t cost, exhaustive::Sequence const& word) {
        auto const& layout = tables.layout;
        std::array<unsigned,26> masks{};
        for (unsigned i = 0; i < layout.old.size(); ++i)
            masks[word[layout.x.find(layout.old[i])]] |= 1u << i;
        Support active = tables.rotation;
        for (unsigned i = 0; i < masks.size(); ++i) {
            if (!masks[i]) continue;
            active = active & tables.groups[masks[i]][tables.category('A'+i)];
            if (active.empty()) return;
        }
        records.visit(cost,word);
    }
};

void narrow(Tables const& tables, exhaustive::Space& space) {
    auto const& layout = tables.layout;
    for (auto& plan : space.plans) {
        for (auto& g : plan.groups) {
            unsigned signs = 0;
            for (unsigned i = 0; i < layout.old.size(); ++i) {
                unsigned site = layout.x.find(layout.old[i]);
                if (g.sites & (1u << site)) signs |= 1u << i;
            }
            for (unsigned i = 0; i < 26; ++i) {
                if (tables.groups[signs][tables.category('A'+i)].empty()) g.letters &= ~(1u << i);
            }
        }
    }
}

void rank(std::filesystem::path const& directory) {
    auto layout = actual();
    Tables tables(layout);
    exhaustive::Space space(layout.x,std::string(exhaustive::width,'.'),Letters{},layout.y,
                            exhaustive::Rulebook::rotation);
    narrow(tables,space);
    std::cout << "model\tprefix\trank\treading\tloss\tforward\treverse\ttried\tbounded\tfinished\n";
    for (std::string model : {"general","author"}) {
        exhaustive::Costs weights(directory / (model+".loss"));
        for (std::string prefix : {"","MEIS"}) {
            Selection select{tables,exhaustive::Top(1024)};
            auto work = exhaustive::Search(weights,select).run(space,prefix);
            unsigned n = 0;
            for (auto const& [loss,text] : select.records.ordered()) {
                auto allowed = tables.evaluate(text).second;
                if (allowed.empty() || !space.contains(text) || weights.score(text,prefix) != loss)
                    throw std::logic_error("Invalid result in conditional ranking");
                std::cout << model << '\t' << prefix << '\t' << ++n << '\t' << text << '\t' << loss << '\t'
                    << allowed.orders[0].count() << '\t' << allowed.orders[1].count() << '\t'
                    << work.tried << '\t' << work.bounded << '\t' << work.finished << '\n';
            }
            if (n != 1024) throw std::logic_error("Incomplete results");
            std::cout.flush();
        }
    }
}
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::invalid_argument("Expected language score directory");
    units::rank(argv[1]);
    return std::cout ? 0 : 2;
}
