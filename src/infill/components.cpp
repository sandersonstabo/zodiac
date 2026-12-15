#include "optimum.hpp"
#include <iostream>

using namespace infill;

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    auto weights = load(argv[1]);
    std::vector<Task> tasks;
    std::string id;
    while (std::cin >> id) tasks.push_back(read(std::cin,id));
    if (!std::cin.eof() || tasks.empty()) return 2;
    std::cout << "problem\tgroups\tlargest\tstates\twinner\tbest\tsecond\tnext\ttruth\tloss\tbelow\tequal\n";
    #pragma omp parallel
    {
        Forecast model(weights);
        #pragma omp for schedule(dynamic)
        for (std::size_t i = 0; i < tasks.size(); ++i) {
            auto const& task = tasks[i];
            auto a = solve(model,task);
            #pragma omp critical
            {
                std::cout << task.id << '\t' << a.groups << '\t' << a.largest << '\t' << a.states;
                for (auto const& e : a.best.entries) std::cout << '\t' << e.word << '\t' << e.loss;
                if (a.best.entries.size() == 1) std::cout << "\t-\t-";
                std::cout << '\t' << task.truth;
                if (task.truth != "-") std::cout << '\t' << a.truth << '\t' << a.below << '\t' << a.equal;
                else std::cout << "\t-\t-\t-";
                std::cout << '\n' << std::flush;
            }
        }
    }
}
