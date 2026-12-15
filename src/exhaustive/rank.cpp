#include "pairs.hpp"
#include "../language.hpp"
#include <iostream>

namespace exhaustive {
using Path = std::filesystem::path;

struct Condition {
    std::string label;
    Rulebook rule;
    bool prefix;
};

std::vector<Condition> variants(bool wider) {
    if (!wider) return {{"historical",Rulebook::historical,false}};
    return {
        {"rotation",Rulebook::rotation,false},
        {"direct",Rulebook::substitution,false},
        {"historical",Rulebook::historical,true},
        {"rotation",Rulebook::rotation,true},
        {"direct",Rulebook::substitution,true}
    };
}

struct Prefixes {
    std::vector<std::string> books, brown;

    explicit Prefixes(Path const& input) {
        if (input.empty()) return;
        books = language::general(input);
        brown = language::Sources(input).held;
    }

    std::string before(Sample const& sample) const {
        if (books.empty() || sample.start < 5) return "";
        auto get = [&](std::string_view text) {
            if (text.substr(sample.start-1,width) != sample.literal)
                throw std::runtime_error("Passage not found in source");
            return std::string(text.substr(sample.start-5,4));
        };
        if (sample.source == "known") {
            auto order = reading_order(sample.profile);
            auto signs = in_order(read_pattern(sample.profile).symbols.substr(0,order.size()),order);
            return get(Solution(sample.profile).decode(signs));
        }
        if (sample.source == "books") return get(books.at(sample.document-1));
        if (sample.source == "brown" && sample.document % 5 == 0)
            return get(brown.at(sample.document/5-1));
        throw std::invalid_argument("Invalid sample source");
    }
};

void controls(Path const& input, Costs const& weights, std::string const& model, std::ostream& out,
              Prefixes const& prefixes, bool paired) {
    bool wider = !prefixes.books.empty();
    std::ifstream file(input);
    std::string row;
    if (!std::getline(file,row) || row != "source\tprofile\tdocument\tstart\tcode\tshown\tliteral")
        throw std::invalid_argument("Invalid control file");
    while (std::getline(file,row)) {
        auto sample = Sample::of(row);
        auto cap = Solution(sample.profile).capacity;
        auto prior = prefixes.before(sample);
        std::optional<JointCount> computed;
        if (paired && sample.shown.find_first_not_of('.') == sample.shown.npos) {
            Cutoffs cutoffs{weights.score(sample.literal),weights.score(sample.literal,prior)};
            if (std::ranges::max(cutoffs) > 105000) {
                Factors factors(sample.code,prior,weights);
                computed = evaluate(factors,Restrictions(factors.split,sample.code),cutoffs);
            }
        }
        for (auto const& condition : variants(wider)) {
            if (condition.prefix && prior.empty()) continue;
            auto prefix = condition.prefix ? prior : "";
            Space space(sample.code,sample.shown,cap,"",condition.rule);
            if (!space.contains(sample.literal)) throw std::runtime_error("True reading excluded");
            Rank rank{weights.score(sample.literal,prefix)};
            bool split = computed && condition.rule != Rulebook::historical;
            Work work;
            if (split) {
                auto const& found = condition.rule == Rulebook::rotation ? computed->constrained : computed->direct;
                if (found.total != space.total) throw std::logic_error("Population mismatch");
                rank.better = found.better[condition.prefix];
                rank.equal = found.tied[condition.prefix];
                work = Work{computed->direct.total,0,found.total};
            } else work = Search(weights,rank).run(space,prefix);
            if (!rank.equal || rank.better + rank.equal > space.total)
                throw std::logic_error("Control not covered");
            if (wider) out << condition.label << '\t' << prefix << '\t';
            out << model << '\t' << row << '\t' << space.total << '\t' << rank.reference << '\t'
                << rank.better << '\t' << rank.equal << '\t' << work.tried << '\t' << work.bounded
                << '\t' << work.finished;
            if (paired) out << '\t' << (split ? "paired" : "branch");
            out << std::endl;
        }
    }
    if (!file.eof()) throw std::runtime_error("Incomplete controls");
}

void target(Costs const& weights, std::string const& model, std::ostream& out, bool wider) {
    auto a = read_pattern("z13").symbols, b = read_pattern("z32").symbols;
    for (auto const& condition : variants(wider)) {
        auto prefix = condition.prefix ? "MEIS" : "";
        for (std::string profile : {"z408","z340"}) {
            bool historical = condition.rule == Rulebook::historical;
            if (!historical && profile == "z340") continue;
            Space space(a,std::string(width,'.'),Solution(profile).capacity,b,condition.rule);
            Top top(1024);
            auto work = Search(weights,top).run(space,prefix);
            unsigned rank = 0;
            for (auto const& [score,text] : top.ordered()) {
                if (!space.contains(text) || weights.score(text,prefix) != score)
                    throw std::logic_error("Candidate fails verification");
                if (wider) out << condition.label << '\t' << prefix << '\t';
                out << model << '\t' << (historical ? profile : "free") << '\t' << ++rank << '\t'
                    << text << '\t' << score << '\t' << space.total << '\t' << work.tried << '\t'
                    << work.bounded << '\t' << work.finished << '\n';
            }
            out.flush();
        }
    }
}
}

int main(int argc, char** argv) {
    if (argc < 3 || argc > 5) throw std::invalid_argument("Expected loss directory, mode and optional controls");
    std::string mode(argv[2]);
    bool paired = mode == "paired";
    bool wider = mode == "wider" || mode == "loose" || paired;
    bool controls = (mode == "controls" && argc == 4) || ((mode == "wider" || paired) && argc == 5);
    if (wider) std::cout << "rule\tprefix\t";
    if (controls) {
        std::cout << "model\tsource\tprofile\tdocument\tstart\tcode\tshown\tliteral\ttotal\tloss"
                     "\tbetter\tequal\ttried\tbounded\tfinished";
        if (paired) std::cout << "\tmethod";
        std::cout << '\n';
    } else if ((mode == "target" || mode == "loose") && argc == 3)
        std::cout << "model\tprofile\trank\treading\tloss\ttotal\ttried\tbounded\tfinished\n";
    else throw std::invalid_argument("Expected controls, target, wider, paired or loose");
    exhaustive::Prefixes prefixes(controls && wider ? argv[4] : "");
    for (std::string model : {"general","author"}) {
        exhaustive::Costs costs(exhaustive::Path(argv[1]) / (model + ".loss"));
        if (controls) exhaustive::controls(argv[3],costs,model,std::cout,prefixes,paired);
        else exhaustive::target(costs,model,std::cout,wider);
    }
    return std::cout ? 0 : 2;
}
