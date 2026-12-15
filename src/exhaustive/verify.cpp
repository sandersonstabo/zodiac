#include "pairs.hpp"
#include <iostream>
#include <map>

namespace exhaustive {
using Id = std::tuple<std::string,std::string,std::string>;
using Records = std::map<Id,std::array<std::vector<Candidate>,2>>;

std::vector<std::string> fields(std::string const& row) {
    std::istringstream stream(row);
    std::vector<std::string> parts;
    std::string item;
    while (std::getline(stream,item,'\t')) parts.push_back(item);
    return parts;
}

void load(Records& data, std::filesystem::path const& input, bool wider) {
    std::ifstream file(input);
    std::string row;
    if (!std::getline(file,row) || !row.starts_with(wider ? "rule\tprefix\t" : "model\tprofile\t"))
        throw std::invalid_argument("Expected a target ranking");
    unsigned offset = wider ? 2 : 0;
    while (std::getline(file,row)) {
        auto x = fields(row);
        if (x.size() != 9+offset) throw std::invalid_argument("Invalid target record");
        auto rule = wider ? x[0] : "historical";
        bool conditioned = wider && x[1] == "MEIS";
        auto& list = data[{x[offset],rule,x[offset+1]}][conditioned];
        if ((wider && !conditioned && x[1] != "") || std::stoul(x[offset+2]) != list.size()+1)
            throw std::invalid_argument("Invalid rank or prefix");
        list.emplace_back(std::stoul(x[offset+4]),x[offset+3]);
    }
    if (!file.eof()) throw std::runtime_error("Incomplete ranking");
}

void inspect(std::filesystem::path const& directory, Records const& rankings) {
    auto x = read_pattern("z13"), y = read_pattern("z32");
    if (rankings.size() != 8) throw std::runtime_error("Expected eight pairs of rankings");
    std::cout << "model\trule\tprofile\tprefix\torder\treading\tloss\ttotal\tbetter\tequal\n";
    for (std::string model : {"general","author"}) {
        Costs costs(directory / (model + ".loss"));
        Factors factors(x.symbols,"MEIS",costs);
        auto const& split = factors.split;
        for (auto const& [key,ranked] : rankings) {
            auto const& [name,rule,profile] = key;
            if (name != model) continue;
            std::optional<Letters> cap;
            if (rule == "historical") cap = Solution(profile).capacity;
            else if (rule != "rotation" && rule != "direct") throw std::invalid_argument("Unknown rule");
            Restrictions criteria(split,x.symbols,y.symbols,cap);
            for (unsigned p = 0; p < 2; ++p) {
                auto const& candidates = ranked[p];
                if (candidates.size() != 1024 || !std::ranges::is_sorted(candidates) ||
                    std::adjacent_find(candidates.begin(),candidates.end()) != candidates.end())
                    throw std::runtime_error("Missing or unordered candidates");
                for (auto const& [score,word] : candidates) {
                    if (!x.matches(word) || !std::ranges::all_of(word,uppercase))
                        throw std::runtime_error("Bad target text");
                    Digits digits{};
                    Eligibility state = criteria.masks[0];
                    std::array<unsigned,26> groups{};
                    for (unsigned i = 0; i < split.names.size(); ++i) {
                        unsigned c = word[x.symbols.find(split.names[i])]-'A';
                        digits[i] = c;
                        if (i < split.outer) {
                            groups[c] |= 1u << i;
                            state = criteria.push(state,groups[c],c);
                        }
                    }
                    unsigned u = digits[split.outer], v = digits[split.outer+1];
                    if (rule != "direct" && !(state.choices(1u << u) & (1u << v)))
                        throw std::runtime_error("Incompatible candidate");
                    if (score != factors.at(digits).value(u,v,p))
                        throw std::runtime_error("Incorrect candidate loss");
                }
            }
            Cutoffs cutoffs{ranked[0].front().first, ranked[1].front().first};
            auto measured = evaluate(factors,criteria,cutoffs);
            Counts const& count = rule == "direct" ? measured.direct : measured.constrained;
            for (unsigned p = 0; p < 2; ++p) {
                auto ties = std::ranges::count_if(ranked[p],[&](auto const& row) { return row.first == cutoffs[p]; });
                if (count.better[p] || static_cast<uint64_t>(ties) != count.tied[p])
                    throw std::runtime_error("Incorrect maximum or tie count");
                std::cout << model << '\t' << rule << '\t' << profile << '\t' << (p ? "MEIS" : "")
                    << '\t' << split.names << '\t' << ranked[p].front().second << '\t' << cutoffs[p]
                    << '\t' << count.total << '\t' << count.better[p] << '\t' << count.tied[p] << std::endl;
            }
        }
    }
}
}

int main(int argc, char** argv) {
    if (argc != 4) throw std::invalid_argument("Expected loss directory and two target rankings");
    exhaustive::Records records;
    exhaustive::load(records,argv[2],false);
    exhaustive::load(records,argv[3],true);
    exhaustive::inspect(argv[1],records);
    return std::cout ? 0 : 2;
}
