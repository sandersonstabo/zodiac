#include "boundary.hpp"
#include "leaders.hpp"
#include <iostream>
#include <iomanip>
#include <map>
#include <sstream>

using namespace emission;

struct Omission {
    std::string label;
    unsigned exclude;
};

void evaluate(linkage::Model const& p,std::string const& corpus,Omission const& setting,
              unsigned j,bool after,unsigned count) {
    auto x=read_pattern("z13").symbols;
    Factorization factors(p,x,"ANz0MK","E[");
    auto result=leaders::find(factors,32768);
    if (result.count!=62990928000ULL) throw std::runtime_error("Missing readings");
    auto mass=result.mass();
    std::map<std::string,unsigned> requested;
    for (auto s:{"OFTHESEMENTOM","INTHEDESERTIS","INTHERECEPTIC","INTHEDECEPTIC","OFTHESEWERTOW",
                 "INTHESELECTIL","SMUCHTHEHOUSE","OFTHEVEREDTOR","OFTHEVERESTOR","OFTHEREMESTOM",
                 "ONTHEDEFECTOF","CHIEFOFAFRICA","OFTHEDERECTOR"}) requested[s]=0;
    for (unsigned i=0;i<result.top.size();++i) {
        auto const& text=result.top[i].text;
        if (i<10 || requested.contains(text)) requested[text]=i+1;
    }
    std::ostringstream out;
    out<<std::setprecision(16);
    for (auto const& [s,rank]:requested) {
        if (s.size()!=x.size()) throw std::logic_error("Invalid selection length");
        for (unsigned i=0;i<x.size();++i) for (unsigned k=0;k<i;++k)
            if ((x[i]==x[k])!=(s[i]==s[k])) throw std::logic_error("Invalid selection key");
        std::array<double,13> terms;
        double weight=1;
        unsigned id=0;
        for (unsigned i=0;i<s.size();++i) {
            id=(id*26+s[i]-'A')%linkage::cells(26,5);
            weight*=terms[i]=p.probabilities[std::min(i+1,5u)][id];
        }
        if (rank && std::abs(result.top[rank-1].mass/weight-1)>1.e-9)
            throw std::runtime_error("Inconsistent ranking probability");
        if (!rank && weight>result.top.back().mass*1.00000001)
            throw std::runtime_error("Selection missed a qualifying text");
        unsigned start=0;
        for (auto k:{0,2,3,4,1}) start=start*26+s[k]-'A';
        out<<j<<'\t'<<corpus<<'\t'<<(after?"after":"reset")<<'\t'<<setting.label<<'\t'<<count
           <<'\t'<<s<<'\t'<<rank<<'\t'<<mass<<'\t'<<weight<<'\t'<<weight/mass<<'\t'<<result.starts[start]/mass;
        for (auto a:terms) out<<'\t'<<a;
        out<<'\n';
    }
    std::cout<<out.str()<<std::flush;
}

int main(int argc,char** argv) {
    if (argc<2 || argc>3) throw std::invalid_argument("Expected reference [start]");
    unsigned begin=argc==3?std::stoul(argv[2]):0;
    std::string corpus=argv[1];
    language::Path dir="build/inputs";
    Training training(dir,corpus);
    language::Model base(training.sources.train);
    std::vector<Omission> cases{{"full",0},{"november",32},{"general",127},{"july",7}};
    for (unsigned j=0;j<language::earlyFiles.size();++j)
        if (j!=5) cases.push_back({language::earlyFiles[j],1u<<j});
    if (begin>=cases.size()) throw std::invalid_argument("Unknown omission");
    if (!begin) {
        std::cout<<"block\tcorpus\tcontext\tomit\tletters\treading\trank\tmass\tweight\tprobability\topening";
        for (unsigned i=1;i<=13;++i) std::cout<<"\tstep"<<i;
        std::cout<<'\n';
    }
    for (unsigned j=begin;j<cases.size();++j) {
        auto const& test=cases[j];
        language::Documents active;
        training.author=Starts{};
        unsigned count=0;
        for (unsigned i=0;i<language::earlyFiles.size();++i) if (!(test.exclude&(1u<<i))) {
            std::ifstream doc(dir/"letters"/language::earlyFiles[i]);
            active.push_back(training.sources.letters.at(i));
            training.author.add(TokenText(doc),active.back());
            count+=active.back().size();
        }
        language::Model author(active);
        double mix=count?.25:0;
        linkage::Model p(base,author,5,mix);
        evaluate(p,corpus,test,j,false,count);
        training.condition(p,base,author,true,mix);
        evaluate(p,corpus,test,j,true,count);
        std::cerr<<corpus<<' '<<test.label<<" complete\n";
    }
}
