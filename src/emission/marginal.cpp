#include "marginal.hpp"
#include <iostream>
#include <iomanip>

using namespace emission;

int main(int argc,char** argv) {
    if (argc!=4) throw std::invalid_argument("Expected reference, span and count of free signs");
    auto span=std::stoi(argv[2]),missing=std::stoi(argv[3]);
    if (missing!=2 && missing!=3) throw std::invalid_argument("Choose two or three variables to eliminate");
    auto model=linkage::model("build/inputs",argv[1],span);
    auto cipher=read_pattern("z13").symbols;
    Factorization f(model,cipher,missing==3?"ANz0M":"ANz0MK",missing==3?"EK[":"E[");
    auto options=comparison();
    std::erase_if(options,[](Spec const& s){return s.code=="z408" && s.method==Operation::page;});
    auto marginal=sum(f,options);
    std::cout<<"capacity\terror\tfeature\tvalue\tprobability\n"<<std::setprecision(16);
    for (unsigned j=0;j<options.size();++j) {
        auto const& spec=options[j];
        auto const& row=marginal[j];
        auto report=[&](std::string const& kind,std::string const& data,double weight){
            std::cout<<spec.code<<'\t'<<spec.error<<'\t'<<kind<<'\t'<<data<<'\t'<<weight<<'\n';
        };
        report("cipher","Z13",row.mass);
        double first=0,last=0;
        for (unsigned d=0;d<=3;++d) {
            first+=row.distance[0][d];
            last+=row.distance[d][0];
        }
        report("phrase","NOT",first/row.mass);
        report("phrase","MAN",last/row.mass);
        report("phrase","NOT_MAN",row.distance[0][0]/row.mass);
        for (unsigned i=0;i<8;++i) {
            auto total=std::accumulate(row.scores[i].begin(),row.scores[i].end(),0.);
            if (std::abs(total/row.mass-1)>1e-9) throw std::runtime_error("Marginal sum mismatch");
            for (int c=0;c<26;++c) report(std::string(1,f.alphabet[i]),std::string(1,'A'+c),row.scores[i][c]/row.mass);
        }
        for (unsigned a=0;a<26;++a) for (unsigned b=0;b<26;++b)
            report("AM",std::string{char('A'+a),char('A'+b)},row.am[a][b]/row.mass);
    }
}
