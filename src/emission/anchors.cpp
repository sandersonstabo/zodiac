#include "forward.hpp"
#include "boundary.hpp"
#include <iostream>
#include <iomanip>

using namespace emission;

int main(int argc,char** argv) {
    if (argc!=4) throw std::invalid_argument("Expected reference, span and initial context or dash");
    auto span=std::stoi(argv[2]);
    auto cue=std::string_view(argv[3]);
    bool word=cue=="start" || cue=="after";
    if (word && span!=5) throw std::invalid_argument("Word conditioning uses span five");
    auto model=word?Training("build/inputs",argv[1]).fitted(cue=="after"):linkage::model("build/inputs",argv[1],span);
    auto cipher=read_pattern("z13").symbols;
    auto prefix=cue=="-"||word?"":cue;
    Factorization f(model,cipher,span<=4?"ANz0M":"ANz0MK",span<=4?"EK[":"E[",prefix);
    auto options=comparison();
    std::erase_if(options,[](Spec const& s){return s.code=="z408" && s.method==Operation::page;});
    std::cout<<"reference\tcontext\tcapacity\terror\tfirst\tlast\tmass\tprobability\n"<<std::setprecision(16);
    auto report=[&](std::string_view name,double error,Distances const& d,double scale){
        double total=0;
        for (unsigned j=0;j<4;++j) for (unsigned k=0;k<4;++k) {
            double p=d[j][k]/scale;
            total+=p;
            if (p<0) throw std::runtime_error("Negative mass");
            std::cout<<argv[1]<<span<<'\t'<<cue<<'\t'<<name<<'\t'<<error<<'\t'<<j<<'\t'<<k<<'\t'<<scale<<'\t'<<p<<'\n';
        }
        if (std::abs(total-1)>1.e-9) throw std::runtime_error("Unnormalized distribution");
    };
    auto prior=accumulated(model,prefix,f.anchors);
    report("language",0,prior,1);
    auto marginal=sum(f,options);
    for (unsigned i=0;i<options.size();++i)
        report(options[i].code,options[i].error,marginal[i].distance,marginal[i].mass);
}
