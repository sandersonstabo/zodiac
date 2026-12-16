#include "panel.hpp"
#include <iostream>
#include <iomanip>
#include <map>

using namespace emission;

struct Window {
    std::string source,mode,form;
    unsigned start;
};

int main(int argc,char** argv) {
    if (argc!=6) throw std::invalid_argument("Expected corpus span particles batches seed");
    auto model=linkage::model("build/inputs",argv[1],std::stoi(argv[2]));
    int n=std::stoi(argv[3]),b=std::stoi(argv[4]);
    if (n<1 || b<2) throw std::invalid_argument("Invalid sample sizes");
    std::mt19937_64 stream(std::stoull(argv[5]));
    std::vector<Window> windows;
    std::map<std::string,size_t> index;
    std::vector<Observation> patterns;
    std::vector<uint64_t> seeds;
    auto registerText=[&](std::string code,std::string mode,std::string const& text,unsigned start) {
        Observation ob(text,"");
        std::string form;
        for (auto c:ob.path) form.push_back('A'+c.id);
        if (index.emplace(form,index.size()).second) {
            patterns.push_back(std::move(ob));
            seeds.push_back(stream());
        }
        windows.push_back({code,mode,form,start});
    };
    registerText("z13","target",read_pattern("z13").symbols,1);
    for (std::string code:{"z408","z340"}) {
        auto message=read_solution(code);
        for (unsigned i=0;i+13<=message.size();++i) {
            auto f=message.window(i,13);
            registerText(code,"historical",f.cipher,i+1);
            registerText(code,"one",f.literal,i+1);
        }
    }
    Counts one;
    one.fill(1);
    Kernel simple(model,one),old(model,inventory("z408")),newer(model,inventory("z340"));
    double eOld=fitted("z408").error,eNew=fitted("z340").error;
    std::vector<std::array<Batches,3>> groups(patterns.size());
    #pragma omp parallel
    {
        Filter reduced(simple,n),first(old,n),second(newer,n);
        Wheels basic(1),left(eOld),right(eNew);
        #pragma omp for schedule(dynamic,1)
        for (size_t j=0;j<patterns.size();++j) {
            std::mt19937_64 random(seeds[j]);
            auto const& observation=patterns[j];
            auto& g=groups[j];
            for (int k=0;k<b;++k) {
                g[0].add(std::exp(reduced.run(basic,observation,random()).first));
                g[1].add(std::exp(first.run(left,observation,random()).first));
                g[2].add(std::exp(second.run(right,observation,random()).first));
            }
        }
    }
    std::cout<<"source\tmode\tstart\tpattern\tunique\tlog_one\trse_one\tlog_z408\trse_z408\tlog_z340\trse_z340\n"
             <<std::setprecision(13);
    for (auto const& w:windows) {
        auto j=index.at(w.form);
        std::cout<<w.source<<'\t'<<w.mode<<'\t'<<w.start<<'\t'<<w.form<<'\t'<<patterns[j].labels.size();
        for (auto const& g:groups[j]) std::cout<<'\t'<<g.logMean()<<'\t'<<g.rse();
        std::cout<<'\n';
    }
}
