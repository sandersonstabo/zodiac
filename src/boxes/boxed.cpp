#include "solver.hpp"
#include "../spacing/vocabulary.hpp"
#include <iostream>
#include <map>
#include <sstream>
#include <tuple>

namespace boxes {
struct Job {
    size_t radians;
    size_t inches;
    std::string name;
    std::vector<Sets> rows;

    Shape shape(bool whole) const {
        Shape layout{32,whole,{}};
        if (whole) layout.words = {{radians-1,radians+6},{inches-1,inches+5}};
        return layout;
    }
};

std::vector<Job> read(std::istream& input) {
    std::map<std::tuple<size_t,size_t,std::string>,std::vector<Sets>> grouped;
    std::string line;
    while (std::getline(input,line)) {
        std::istringstream in(line);
        size_t r, i;
        std::string name, extra;
        if (!(in >> r >> i >> name) || !r || r > 26 || !i || i > 27 ||
                !(i+6 <= r || r+7 <= i)) throw std::invalid_argument("Invalid units");
        Sets sets(32);
        for (auto& option : sets)
            if (!(in >> option) || !option || option > alphabet) throw std::invalid_argument("Invalid row");
        if (in >> extra) throw std::invalid_argument("Extra fields");
        for (auto const& [start,unit] : {std::pair{r,exact("RADIANS")},std::pair{i,exact("INCHES")}})
            if (!std::equal(unit.begin(),unit.end(),sets.begin()+start-1))
                throw std::invalid_argument("Missing literal unit");
        grouped[{r,i,name}].push_back(std::move(sets));
    }
    std::vector<Job> jobs;
    for (auto& [key,rows] : grouped) {
        auto const& [r,i,name] = key;
        jobs.push_back({r,i,name,std::move(rows)});
    }
    return jobs;
}

std::string evaluate(Store& store, Job const& job) {
    std::ostringstream output;
    Number strings = 0;
    for (auto const& row : job.rows) strings += boxes::size(row);
    for (bool strict : {false,true}) {
        Result total;
        auto shape = job.shape(strict);
        for (auto const& row : job.rows) total.include(store.run(shape,row));
        auto k = shape.k();
        for (bool soft : {false,true}) {
            auto const& path = total.best(k,soft);
            Number weight = path.count;
            if (soft && &path == &total.literal) weight *= k;
            Number mass = soft ? total.mass.score(k) : total.mass.literal;
            Number chosen = 0;
            if (weight != 0) {
                auto res = store.run(shape,exact(path.display));
                chosen = soft ? res.mass.score(k) : res.mass.literal;
            }
            if (mass < chosen || chosen < weight || (!weight && mass))
                throw std::logic_error("Inconsistent path score");
            output << job.radians << '\t' << job.inches << '\t' << job.name << '\t'
                << (strict ? "whole" : "clipped") << '\t' << (soft ? "spelling" : "literal") << '\t'
                << job.rows.size() << '\t' << strings << '\t' << path.display << '\t' << path.words << '\t'
                << weight << '\t' << chosen << '\t' << mass << '\n';
        }
    }
    return output.str();
}
}

int main(int argc, char** argv) {
    using namespace boxes;
    if (argc < 2 || argc > 4) return 1;
    auto jobs = read(std::cin);
    auto corpus = Corpus(data(argc,argv),{32});
    std::cout << "radians\tinches\tmode\tboundary\tmodel\trows\tstrings\treading\tsegments\tpath\tchosen\ttotal\n";
    std::vector<std::string> outputs(jobs.size());
    #pragma omp parallel
    {
        boxes::Store bank(corpus);
        #pragma omp for schedule(dynamic)
        for (size_t i = 0; i < jobs.size(); ++i) outputs[i] = evaluate(bank,jobs[i]);
    }
    for (auto const& s : outputs) std::cout << s;
}
