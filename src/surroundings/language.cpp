#include "tokens.hpp"
#include <chrono>
#include <iostream>
#include <iomanip>
#include <sstream>

namespace surroundings {
void print(Weight t,unsigned n) {
    std::cout<<'\t'<<t.book<<'\t'<<.5*(t.book+t.typoBook/(25*n))
             <<'\t'<<t.writer<<'\t'<<.5*(t.writer+t.typoWriter/(25*n));
}

void score(Sources const& model,std::vector<Sample> const& cases,std::string const& family,unsigned first,unsigned end) {
    Distribution totals(model);
    size_t start=0;
    auto clock=std::chrono::steady_clock::now();
    while (start<cases.size()) {
        size_t next=start;
        Batch batch;
        std::vector<size_t> indices;
        while (next<cases.size() && batch.registry.size()<360000 && batch.boxes.size()<3200000) {
            auto const& t=cases[next++];
            if ((family!="all" && t.family!=family) || t.index<first || t.index>=end) continue;
            indices.push_back(next-1);
            batch.add(t);
        }
        start=next;
        if (!indices.size()) continue;
        batch.registry.close();
        totals.evaluate(batch.registry);
        for (size_t n=0;n<indices.size();++n) {
            auto const& t=cases[indices[n]];
            auto const& block=batch.cases[n];
            auto const& p=t.plan;
            std::cout<<t.family<<'\t'<<t.index<<'\t'<<p.r<<'\t'<<p.i<<'\t'<<decimal(block.ordinary.volume)
                     <<'\t'<<decimal(block.reduced.volume);
            print(totals.sum(batch,block.ordinary),19);
            print(totals.sum(batch,block.reduced),19);
            std::cout<<'\n';
        }
        std::cout.flush();
        auto elapsed=std::chrono::duration<double>(std::chrono::steady_clock::now()-clock).count();
        std::cerr<<next<<" "<<indices.size()<<" "<<batch.boxes.size()<<" "<<batch.registry.size()<<" "<<elapsed<<'\n';
    }
}
}

int main(int argc,char** argv) {
    using namespace surroundings;
    if (argc!=6) throw std::invalid_argument("Expected inputs, writer sample, family, begin, end");
    auto cases=samples(1024);
    auto model=surroundings::training(argv[1],argv[2]);
    std::cerr<<model.books<<" "<<model.writer<<" tokens\n";
    std::cout<<std::setprecision(16)<<"family\tindex\tr\ti\tordinary\tcount";
    for (auto label:{"loose","tight"}) for (auto source:{"book","writer"}) for (auto spelling:{"literal","edited"})
        std::cout<<'\t'<<label<<"_"<<source<<"_"<<spelling;
    std::cout<<'\n';
    score(model,cases,argv[3],std::stoul(argv[4]),std::stoul(argv[5]));
}
