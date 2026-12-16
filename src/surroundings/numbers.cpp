#include "layouts.hpp"
#include "numbers.hpp"
#include <iostream>

int main(int argc,char** argv) {
    using namespace surroundings;
    if (argc!=2) throw std::invalid_argument("Expected shuffles per start");
    auto cases=samples(std::stoul(argv[1]));
    std::cout<<"family\tindex\tshort\tr\ti\tskip\troom\texact\tedited\tpairs0\tpairs1\tboth\n";
    #pragma omp parallel for ordered schedule(dynamic,8)
    for (size_t j=0;j<cases.size();++j) {
        auto const& [family,text,id,skip,p]=cases[j];
        bool room=p.widths[0]>=3 && p.widths[1]>=3;
        NumberPairs result;
        if (room && skip<=4)
            Partition(p,4).enumerate([&](Cells const& cells){result.add(cells,p.widths);});
        unsigned both=0;
        for (unsigned a=0;a<numbers.size();++a)
            both+=std::popcount(result.exact.pairs[a]&result.edited.pairs[a]);
        #pragma omp ordered
        {
            std::cout<<family<<'\t'<<id<<'\t'<<text<<'\t'<<p.r<<'\t'<<p.i<<'\t'<<skip<<'\t'
                <<room<<'\t'<<decimal(result.exact.count)<<'\t'<<decimal(result.edited.count)
                <<'\t'<<result.exact.total()<<'\t'<<result.edited.total()<<'\t'<<both<<'\n';
        }
    }
}
