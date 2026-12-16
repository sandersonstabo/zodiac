#include "endpoints.hpp"

#include <filesystem>
#include <fstream>
#include <iostream>

namespace {
using namespace runs::endpoints;
using Path=std::filesystem::path;

struct Tallies {
    std::vector<Counts> histogram;
    explicit Tallies(int size):histogram(size+1) {}

    void add(const Counts& scores) {
        for(int j=0;j<6;++j) ++histogram[scores[j]][j];
    }

    void merge(const Tallies& t) {
        for(size_t i=0;i<histogram.size();++i) {
            for(int j=0;j<6;++j) histogram[i][j]+=t.histogram[i][j];
        }
    }

    void write(std::ostream& out,const std::string& group) const {
        for(size_t i=0;i<histogram.size();++i) {
            for(int j=0;j<6;++j) if(histogram[i][j]) {
                out<<group<<'\t'<<names[j]<<'\t'<<i<<'\t'<<histogram[i][j]<<'\n';
            }
        }
    }
};

void scan(const Path& path) {
    std::ifstream file(path/"phrases.tsv");
    std::string line;
    if(!std::getline(file,line) || line!="text\tphrase") throw std::runtime_error("Missing wording table");
    std::array<std::vector<std::string>,3> sets;
    int size=0;
    while(std::getline(file,line)) {
        const auto s=line.substr(0,line.find('\t'));
        sets.at(s.size()-31).push_back(s);
        ++size;
    }
    const Search search(sets);
    const auto all=pairings();
    std::ofstream out(path/"pairings.tsv");
    out<<"pairing\tobserved";
    for(auto key:names) out<<'\t'<<key;
    out<<'\n';
    for(auto p:all) {
        for(int i=0;i<6;++i) out<<p[i]+1;
        out<<'\t'<<(p==order);
        for(auto count:search(target,p)) out<<'\t'<<count;
        out<<'\n';
    }
    out.close();
    if(!out) throw std::runtime_error("Pairing table write failed");
    Tallies total(size),topology(size),none(size);
    #pragma omp parallel
    {
        Tallies subset(size),same(size),empty(size);
        #pragma omp for schedule(dynamic,1)
        for(int ab=0;ab<32*32;++ab) {
            const int a=ab/32,b=ab%32;
            if(a>=b) continue;
            for(int c=b+1;c<29;++c)
            for(int d=c+1;d<30;++d)
            for(int e=d+1;e<31;++e)
            for(int f=e+1;f<32;++f) {
                const Positions x{a,b,c,d,e,f};
                for(auto p:all) {
                    const auto scores=search(x,p);
                    subset.add(scores);
                    if(p==order) same.add(scores);
                    if(!scores[0]) empty.add(scores);
                }
            }
        }
        #pragma omp critical
        {
            total.merge(subset);
            topology.merge(same);
            none.merge(empty);
        }
    }
    std::ofstream results(path/"distribution.tsv");
    results<<"group\ttest\tscore\tarrangements\n";
    total.write(results,"all");
    topology.write(results,"sameOrder");
    none.write(results,"noExact");
    results.close();
    if(!results) throw std::runtime_error("Distribution write failed");
}
}

int main(int argc,char** argv) {
    if(argc!=2) {
        std::cerr<<"run_endpoints TABLE_DIRECTORY\n";
        return 2;
    }
    scan(argv[1]);
}
