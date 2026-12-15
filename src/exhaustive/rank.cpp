#include "search.hpp"
#include <iostream>

namespace exhaustive {
using Path = std::filesystem::path;

void controls(Path const& input, Costs const& weights, std::string const& model, std::ostream& out) {
    std::ifstream file(input);
    std::string row;
    if (!std::getline(file,row) || row != "source\tprofile\tdocument\tstart\tcode\tshown\tliteral")
        throw std::invalid_argument("Invalid control file");
    while (std::getline(file,row)) {
        auto sample = Sample::of(row);
        auto cap = Solution(sample.profile).capacity;
        Space space(sample.code,sample.shown,cap);
        if (!space.contains(sample.literal)) throw std::runtime_error("True reading excluded");
        Rank rank{weights.score(sample.literal)};
        auto work = Search(weights,rank).run(space);
        if (!rank.equal || rank.better + rank.equal > space.total)
            throw std::logic_error("Control not covered");
        out << model << '\t' << row << '\t' << space.total << '\t' << rank.reference << '\t'
            << rank.better << '\t' << rank.equal << '\t' << work.tried << '\t' << work.bounded
            << '\t' << work.finished << std::endl;
    }
    if (!file.eof()) throw std::runtime_error("Incomplete controls");
}

void target(Costs const& weights, std::string const& model, std::ostream& out) {
    auto a = read_pattern("z13").symbols, b = read_pattern("z32").symbols;
    for (std::string profile : {"z408","z340"}) {
        Space space(a,std::string(width,'.'),Solution(profile).capacity,b);
        Top top(1024);
        auto work = Search(weights,top).run(space);
        unsigned rank = 0;
        for (auto const& [score,text] : top.ordered()) {
            if (!space.contains(text) || weights.score(text) != score)
                throw std::logic_error("Candidate fails verification");
            out << model << '\t' << profile << '\t' << ++rank << '\t' << text << '\t' << score << '\t'
                << space.total << '\t' << work.tried << '\t' << work.bounded << '\t' << work.finished << '\n';
        }
        out.flush();
    }
}
}

int main(int argc, char** argv) {
    if (argc < 3 || argc > 4) throw std::invalid_argument("Expected loss directory, mode and optional controls");
    std::string mode(argv[2]);
    if (mode == "controls" && argc == 4)
        std::cout << "model\tsource\tprofile\tdocument\tstart\tcode\tshown\tliteral\ttotal\tloss"
                     "\tbetter\tequal\ttried\tbounded\tfinished\n";
    else if (mode == "target" && argc == 3)
        std::cout << "model\tprofile\trank\treading\tloss\ttotal\ttried\tbounded\tfinished\n";
    else throw std::invalid_argument("Expected controls plus file or target");
    for (std::string model : {"general","author"}) {
        exhaustive::Costs costs(exhaustive::Path(argv[1]) / (model + ".loss"));
        if (mode == "controls") exhaustive::controls(argv[3],costs,model,std::cout);
        else exhaustive::target(costs,model,std::cout);
    }
    return std::cout ? 0 : 2;
}
