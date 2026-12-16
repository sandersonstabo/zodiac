#include "boundary.hpp"
#include <iostream>
#include <iomanip>

using namespace emission;

double probability(linkage::Model const& p,std::string_view prefix,std::string_view word) {
    auto n=prefix.size();
    unsigned id=0;
    for (char c:prefix.substr(n>4?n-4:0)) id=id*26+c-'A';
    double mass=1.;
    for (char c:word) {
        id=id*26+c-'A';
        mass*=p.probabilities[std::min<size_t>(++n,5)][id];
        id%=26*26*26*26;
    }
    return mass;
}

int main(int argc,char** argv) {
    if (argc!=2) throw std::invalid_argument("Expected reference corpus");
    std::filesystem::path input="build/inputs";
    Training fit(input,argv[1]);
    auto start=fit.fitted(false),after=fit.fitted(true);
    auto plain=linkage::Model(language::Model(fit.sources.train),language::Model(fit.sources.letters),5,.25);
    std::cout<<"training\tsample\tfile\tposition\treset\tcue\tstart\tafter\n"<<std::setprecision(16);
    auto present=[&](std::string_view sample,std::string_view name,unsigned pos,std::string_view u,std::string_view x){
        std::cout<<argv[1]<<'\t'<<sample<<'\t'<<name<<'\t'<<pos<<'\t'<<probability(plain,"",x)<<'\t'
                 <<probability(plain,u,x)<<'\t'<<probability(start,"",x)<<'\t'<<probability(after,"",x)<<'\n';
    };
    auto examine=[&](std::string_view sample,std::string_view name,TokenText const& doc){
        auto letters=std::string_view(doc.text);
        for (unsigned i=1;i<doc.starts.size();++i) {
            unsigned pos=doc.starts[i];
            if (!doc.follows(i,"IS") || pos+4>letters.size()) continue;
            present(sample,name,pos+1,letters.substr(0,pos),letters.substr(pos,4));
        }
    };
    std::ifstream list(input/"brown"/"cats.txt");
    unsigned i=0,cases=0;
    std::string name,genre;
    while (list>>name>>genre) {
        if (++i%5!=0) continue;
        std::ifstream doc(input/"brown"/name);
        TokenText article(doc,true);
        if (article.text!=fit.sources.held.at(cases++)) throw std::logic_error("Test corpus mismatch");
        examine("held",name,article);
    }
    if (cases!=100) throw std::runtime_error("Missing test files");
    std::ifstream solved("data/solutions/z340.txt");
    examine("solved","z340",TokenText(solved));
    for (char c='A';c<='Z';++c) {
        std::string text{'A',c,'M','N'};
        for (unsigned count=1;count<=4;++count)
            present("prefix",text,count,"MYNAMEIS",std::string_view(text).substr(0,count));
    }
    std::cerr<<"training\tstarts\tis\tsuffix\tpreceding_h\this\tstandalone\tarm\tarmn\tis_arm\tis_armn\n";
    auto record=[](std::string_view label,Starts const& counts) {
        auto total=[](Extensions const& data){
            return std::accumulate(data.freq[1].begin(),data.freq[1].end(),0u);
        };
        std::cerr<<label<<'\t'<<total(counts.boundary)<<'\t'<<total(counts.verb)<<'\t'
                 <<counts.suffix<<'\t'<<counts.precedingH<<'\t'<<counts.his<<'\t'<<counts.standalone<<'\t'
                 <<counts.boundary.count("ARM")<<'\t'<<counts.boundary.count("ARMN")<<'\t'
                 <<counts.verb.count("ARM")<<'\t'<<counts.verb.count("ARMN")<<'\n';
    };
    record(argv[1],fit.common);
    record("letters",fit.author);
}
