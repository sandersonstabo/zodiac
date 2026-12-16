#include "layouts.hpp"
#include <iostream>
#include <sstream>

int main(int argc,char** argv) {
    using namespace surroundings;
    if (argc!=2) throw std::invalid_argument("Expected number of shuffles per placement");
    auto cases=samples(std::stoul(argv[1]));
    std::cerr<<cases.size()<<" layouts\n";
    std::cout<<"family\tindex\tshort\tlong\tr\ti\tskip\tordinary\tboxes\tcount\n";
    #pragma omp parallel for ordered schedule(dynamic,4)
    for (size_t j=0;j<cases.size();++j) {
        auto const& [family,shortText,id,skip,p]=cases[j];
        unsigned boxes=0;
        Size count=0;
        if (skip<=4)
            Partition(p,4).enumerate([&](Cells const& c){
                count+=size(c);
                ++boxes;
            });
        if (count>p.unconstrained() || bool(count)!=(skip<=4)) throw std::logic_error("Invalid partition");
        std::ostringstream line;
        line<<family<<'\t'<<id<<'\t'<<shortText<<'\t'<<p.y<<'\t'<<p.r<<'\t'<<p.i<<'\t'<<skip<<'\t'
            <<decimal(p.unconstrained())<<'\t'<<boxes<<'\t'<<decimal(count)<<'\n';
        #pragma omp ordered
        {
            std::cout<<line.str();
            if (j%2048==0) {
                std::cout.flush();
                std::cerr<<j+1<<"\n";
            }
        }
    }
}
