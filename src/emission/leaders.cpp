#include "leaders.hpp"
#include "boundary.hpp"
#include <fstream>
#include <iostream>
#include <iomanip>

using namespace emission;

int main(int argc,char** argv) {
    if (argc!=6 && argc!=7) throw std::invalid_argument("Expected corpus span context size prefix-table [order at 9 to 11]");
    int span=std::stoi(argv[2]);
    std::string context=argv[3];
    if (context!="reset" && !(span==5 && context=="after")) throw std::invalid_argument("Invalid context");
    auto model=context=="reset"?linkage::model("build/inputs",argv[1],span):Training("build/inputs",argv[1]).fitted(true);
    auto message=read_pattern("z13").symbols;
    if (argc==7) {
        auto order=std::string_view(argv[6]);
        if (!std::ranges::is_permutation(order,std::string_view("123"))) throw std::invalid_argument("Invalid order");
        auto source=message.substr(8,3);
        for (unsigned i=0;i<3;++i) message[8+i]=source.at(order[i]-'1');
    }
    Factorization factors(model,message,"ANz0MK","E[");
    auto result=leaders::find(factors,std::stoul(argv[4]));
    if (result.count!=62990928000ULL) throw std::runtime_error("Missing readings");
    auto total=result.mass();
    leaders::Best best(256);
    unsigned distinct=0;
    for (unsigned i=0;i<result.starts.size();++i) if (result.starts[i]>0) {
        ++distinct;
        if (result.starts[i]>=best.minimum()) best.add({leaders::opening(26,i),result.starts[i]});
    }
    if (distinct!=7893600) throw std::runtime_error("Missing openings");
    std::ofstream prefixes(argv[5]);
    if (!prefixes) throw std::runtime_error("Cannot open prefix table");
    prefixes<<"prefix\trank\tprobability\n"<<std::setprecision(15);
    unsigned rank=0;
    for (auto const& row:best.finish()) prefixes<<row.text<<'\t'<<++rank<<'\t'<<row.mass/total<<'\n';
    prefixes.flush();
    if (!prefixes) throw std::runtime_error("Cannot write prefix table");
    std::cout<<"rank\ttext\tmass\tprobability\tcumulative\n"<<std::setprecision(16);
    double sum=0;
    rank=0;
    for (auto const& row:result.top) {
        sum+=row.mass;
        std::cout<<++rank<<'\t'<<row.text<<'\t'<<row.mass<<'\t'<<row.mass/total<<'\t'<<sum/total<<'\n';
    }
    std::cerr<<std::setprecision(15)<<"readings "<<result.count<<" mass "<<total<<" retained "<<sum/total<<'\n';
}
