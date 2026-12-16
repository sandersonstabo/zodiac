#include "sparse.hpp"
#include <iostream>
#include <iomanip>

using namespace emission;

struct Row {
    Spec spec;
    unsigned level;
    unsigned block;
    uint64_t seed;
};

int main(int argc,char** argv) {
    if (argc!=9 && argc!=10)
        throw std::invalid_argument("Expected corpus span direct|merge levels particles batches groups seed [start]");
    auto span=std::stoi(argv[2]);
    std::string method=argv[3],levels=argv[4];
    bool merge=method=="merge";
    if (method!="direct" && !merge) throw std::invalid_argument("Unknown estimator");
    int n=std::stoi(argv[5]),batches=std::stoi(argv[6]),groups=std::stoi(argv[7]);
    if (n<1 || batches<1 || (!merge && batches!=1) || groups<2) throw std::invalid_argument("Invalid sample sizes");
    auto p=linkage::model("build/inputs",argv[1],span);
    auto pair=examples("target",1).front();
    auto xy=pair.reading(),yx=Observation(pair.y,pair.x);
    auto printed=panel().front();
    Single left(pair.x,printed.x,diagonal::shared),right(pair.y,printed.y,diagonal::shared);
    std::vector<Row> work;
    std::mt19937_64 random(std::stoull(argv[8]));
    for (auto spec:comparison()) {
        if (spec.method==Operation::page) {
            if (spec.code=="z408") continue;
            spec.method=Operation::reading;
        }
        for (auto level:knots) {
            if (levels!="all" && (levels!="ends" || (level!=0 && level!=8)) && levels!=std::to_string(level)) continue;
            for (int i=0;i<groups;++i) work.push_back({spec,level,unsigned(i),random()});
        }
    }
    auto start=argc==10?std::stoull(argv[9]):0;
    if (start>=work.size()) throw std::invalid_argument("Missing restriction level or starting index");
    if (start==0)
        std::cout<<"capacity\terror\tq\tgroup\tx\ty"<<(merge?"\tpositive\texact\thits":"\txy\tyx")<<"\n";
    std::cout<<std::setprecision(15);
    #pragma omp parallel
    {
        Population<Restricted> population(n);
        #pragma omp for schedule(dynamic,1) ordered
        for (size_t j=start;j<work.size();++j) {
            auto const& [spec,level,id,seed]=work[j];
            double q=level/8.;
            Equality out;
            if (merge) {
                Merger merger(p,spec,n,batches,q);
                out=merger.run(left,right,seed);
            } else {
                Kernel kernel(p,spec.capacity);
                Restriction selected(kernel,spec.error,q);
                Wheels wheels(spec.error);
                std::mt19937_64 generator(seed);
                auto ignore=[](State const&,double){};
                auto a=selected.run(population,wheels,xy,true,generator(),ignore);
                auto b=selected.run(population,wheels,yx,false,generator(),ignore);
                out.x=std::exp(a.first);
                out.y=std::exp(b.first);
                out.positive=std::exp(a.pair);
                out.exact=std::exp(b.pair);
            }
            #pragma omp ordered
            {
                std::cout<<spec.code<<'\t'<<spec.error<<'\t'<<level<<"/8\t"<<id<<'\t'<<out.x<<'\t'<<out.y
                         <<'\t'<<out.positive<<'\t'<<out.exact;
                if (merge) std::cout<<'\t'<<out.hits;
                std::cout<<'\n';
                if (id%16==15 || id+1==unsigned(groups)) std::cout.flush();
            }
        }
    }
}
