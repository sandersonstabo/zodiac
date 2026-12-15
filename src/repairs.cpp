#include "rotation/reading.hpp"
#include "rotation/calibration.hpp"

#include <iostream>

namespace {

std::string fields(edits::Histogram const& h) {
    std::string result;
    for (auto c : h) result += "\t" + std::to_string(c);
    return result;
}

std::string measure(edits::Model const& model, history::Catalog const& subjects,
                    std::string const& plan, history::Strings const& masks, std::string const& freedom) {
    auto lock = freedom == "both" ? 0 : (edits::single(13) - 1);
    if (freedom == "short") lock = ~lock;
    int limit = 3;
    edits::Pool right(model,masks,13,32,limit,lock);
    std::string out;
    for (auto const& [name, list] : subjects) {
        if (freedom != "both" && name != "combined" && name != "mascot") continue;
        edits::Pool left(model,list,0,13,limit,lock);
        edits::Summary totals(model,left,right,limit,lock,true);
        out += plan + "\t" + freedom + "\t" + name + "\t" + std::to_string(list.size()) + "\t" +
               std::to_string(masks.size()) + fields(left.counts) + fields(right.counts) + fields(totals.pairs)
               + fields(totals.short_hits) + fields(totals.long_hits) + "\n";
    }
    return out;
}

}

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    if (std::string(argv[1]) == "--calibration") {
        std::cout << "source\tkind\ti\tj\tunique13\tunique32\tshared\tshort\tlong\tliteral\tconventional\n";
        for (std::string code : {"z408","z340","z340_printed"}) {
            auto jobs = edits::samples(code, 2000);
            std::vector<std::string> rows(jobs.size());
            #pragma omp parallel for schedule(dynamic)
            for (size_t i = 0; i < jobs.size(); ++i) rows[i] = edits::summarize(jobs[i], 6);
            for (auto const& row : rows) std::cout << row;
        }
        return 0;
    }
    auto groups = history::short_sets(argv[1]);
    groups["mascot"] = {"ALFREDENEUMAN"};
    edits::Model model(read_pattern("z13").symbols,read_pattern("z32").symbols);
    history::Catalog tasks = {
        {"suffix",clues::suffix("INCHES", false)},
        {"both",clues::anchors("RADIANS","INCHES",false)},
        {"both_end",clues::anchors("RADIANS","INCHES",true)},
        {"reverse",clues::anchors("INCHES","RADIANS",false)},
        {"published",history::select(std::string(argv[1]) + "/direct.tsv",1,32,0)}
    };
    for (auto const& [key, phrases] : clues::language()) {
        if (key == "bare") continue;
        tasks["phrases_" + key] = phrases;
    }
    std::cout << "plan\tchanges\tpool\tstrings\tmasks";
    for (auto prefix : {"s","m","pairs","short","long"})
        for (int n = 0; n <= 3; ++n) std::cout << '\t' << prefix << n;
    std::cout << '\n';
    std::vector<std::pair<std::string,std::string>> jobs;
    for (auto const& [name, words] : tasks)
        for (std::string freedom : {"both","short","long"}) jobs.emplace_back(name,freedom);
    std::vector<std::string> lines(jobs.size());
    #pragma omp parallel for schedule(dynamic)
    for (size_t i = 0; i < jobs.size(); ++i) {
        auto const& [plan, freedom] = jobs[i];
        lines[i] = measure(model,groups,plan,tasks.at(plan),freedom);
    }
    for (auto const& line : lines) std::cout << line;
}
