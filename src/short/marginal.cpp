#include "bounds.hpp"
#include "../spacing/vocabulary.hpp"
#include <iostream>
#include <sstream>

namespace shortwords {
using Board = std::vector<Contests>;

inline Board read(std::filesystem::path const& path, Families const& families) {
    Board board(families.cases.size());
    std::ifstream in(path);
    std::string row;
    if (!std::getline(in,row)) throw std::invalid_argument("Missing thresholds");
    for (size_t index = 0; index < board.size(); ++index) {
        auto const& c = families.cases[index];
        for (unsigned i = 0; i < 4; ++i) {
            if (!std::getline(in,row)) throw std::invalid_argument("Missing row");
            std::istringstream cells(row);
            std::vector<std::string> parts;
            std::string cell;
            while (std::getline(cells,cell,'\t')) parts.push_back(cell);
            if (parts.size()!=15 || parts[0]!="0" || parts[1]!=std::to_string(sequenceCount) ||
                parts[2]!=c.name || parts[3]!=std::to_string(c.r) || parts[4]!=std::to_string(c.i) ||
                parts[5]!=(i<2 ? "clipped" : "whole") || parts[6]!=(i%2 ? "spelling" : "literal") ||
                parts[9].size()!=13) throw std::invalid_argument("Unexpected threshold format");
            auto& test = board[index][i];
            test.floor = Number(parts[13]);
            if (test.floor<=0) throw std::invalid_argument("Nonpositive threshold");
            auto letters = boxes::exact(parts[9]);
            std::ranges::copy(letters,test.origin.begin());
        }
    }
    if (std::getline(in,row)) throw std::invalid_argument("Extra row");
    return board;
}

void print(Board const& board, Families const& families, boxes::Store& lookup) {
    std::cout << "domain\tradians\tinches\tboundary\tmodel\tat_floor\tbetter\ttop_ties\treading\tsegments\tmaximum\tfloor\n";
    for (size_t id = 0; id < board.size(); ++id) {
        auto const& c = families.cases[id];
        for (unsigned j = 0; j < 4; ++j) {
            auto const& d = board[id][j];
            if (!d.equals || d.found != 1 || !d.top.ties) throw std::logic_error("Missed floor");
            auto best = lookup.run({13,j>=2,{}},d.top.row);
            auto const& path = best.best(325,j%2);
            Number a = j%2 ? best.mass.score(325) : best.mass.literal;
            if (d.top.score!=a || (a>d.floor)!=bool(d.better)) throw std::logic_error("Incorrect maximum");
            std::cout << c.name << '\t' << c.r << '\t' << c.i << '\t' << (j<2 ? "clipped" : "whole")
                << '\t' << (j%2 ? "spelling" : "literal") << '\t' << d.equals << '\t' << d.better
                << '\t' << d.top.ties << '\t' << path.display << '\t' << path.words
                << '\t' << d.top.score << '\t' << d.floor << '\n';
        }
    }
}
}

int main(int argc, char** argv) {
    using namespace shortwords;
    if (argc < 3 || argc > 5) return 1;
    Families families(read_pattern("z13").symbols,read_pattern("z32").symbols);
    auto initial = read(argv[1],families);
    Board all = initial;
    auto corpus = Corpus(spacing::data(argc-1,argv+1),{13});
    Lexicon index(corpus);
    unsigned finished = 0;
    uint64_t nodes = 0, leaves = 0;
    #pragma omp parallel reduction(+:nodes,leaves)
    {
        Board local = initial;
        Limits limits(index,corpus.tokens);
        #pragma omp for schedule(dynamic,24)
        for (unsigned code = 0; code < sequenceCount; ++code) {
            auto v = letters(code);
            limits.solver.start(v);
            for (auto const& row : families.regions(v)) solve(limits,v,row,local);
            unsigned processed;
            #pragma omp atomic capture
            processed = ++finished;
            if (processed%32768 == 0) std::cerr << processed << " completed assignments to repeated signs\n";
        }
        nodes += limits.nodes;
        leaves += limits.leaves;
        #pragma omp critical
        for (size_t i = 0; i < all.size(); ++i)
            for (size_t j = 0; j < 4; ++j) all[i][j].combine(local[i][j]);
    }
    std::cerr << nodes << " boxes, " << leaves << " qualifying leaves\n";
    boxes::Store bank(corpus);
    print(all,families,bank);
}
