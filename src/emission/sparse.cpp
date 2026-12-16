#include "sparse.hpp"
#include "boundary.hpp"
#include <iomanip>
#include <iostream>

using namespace emission;

int main(int argc,char** argv) {
    if (argc!=4) throw std::invalid_argument("Expected corpus span conditioning");
    auto span=std::stoi(argv[2]);
    auto context=std::string_view(argv[3]);
    if (context!="reset" && !(context=="after" && span==5))
        throw std::invalid_argument("Use reset or span-five after");
    auto p=context=="reset"?linkage::model("build/inputs",argv[1],span):Training("build/inputs",argv[1]).fitted(true);
    auto specs=comparison();
    std::erase_if(specs,[&](auto const& s){
        return s.method==Operation::page && s.code=="z408";
    });
    auto cipher=read_pattern("z13").symbols;
    Factorization factors(p,cipher,span<=4?"ANz0M":"ANz0MK",span<=4?"EK[":"E[");
    SparseGrid grid(factors,specs);
    auto result=grid.collect(factors);
    std::cout<<"reference\tcontext\tcapacity\terror\tq\tmass\tNOT_MAN\tdistance1\tdistance2\tam\tpeak\n"
             <<std::setprecision(16);
    for (unsigned k=0;k<specs.size();++k) {
        auto report=[&](std::string const& name,Marginal const& row) {
            auto const& d=row.distance;
            double first=d[1][0]+d[0][1];
            double second=d[2][0]+d[1][1]+d[0][2];
            double best=-1;
            std::string top;
            for (unsigned a=0;a<26;++a) for (unsigned b=0;b<26;++b)
                if (row.am[a][b]>best) {
                    best=row.am[a][b];
                    top={char('A'+a),char('A'+b)};
                }
            std::cout<<argv[1]<<span<<'\t'<<context<<'\t'<<specs[k].code<<'\t'<<specs[k].error<<'\t'<<name<<'\t'
                     <<row.mass<<'\t'<<d[0][0]/row.mass<<'\t'<<first/row.mass<<'\t'<<second/row.mass<<'\t'
                     <<top<<'\t'<<best/row.mass<<'\n';
        };
        for (unsigned i=0;i<knots.size();++i) report(std::to_string(knots[i])+"/8",result[k][i]);
        report("flat",average(result[k],false));
        report("endpoints",average(result[k],true));
    }
}
