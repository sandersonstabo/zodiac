#include "visible.hpp"
#include "dictionary.hpp"
#include "../reading.hpp"
#include <iomanip>
#include <iostream>
#include <sstream>

namespace attestation::visible {
struct Sample {
    std::string id;
    size_t position;
    size_t whole;
    std::string key;
    Puzzle q;
    std::string truth;
};

std::vector<Sample> targets(Folder const& rows) {
    std::string line,m;
    std::ifstream in(rows);
    if (!std::getline(in,line) || !line.starts_with("mask\texactSources\t"))
        throw std::invalid_argument("Expected mask scores");
    bool custom=line.starts_with("mask\texactSources\tsigns\t");
    auto x=read_pattern("z13").symbols;
    std::map<std::pair<std::string,std::string>,unsigned> patterns;
    while (std::getline(in,line)) {
        std::istringstream l(line);
        unsigned real;
        std::string signs=x;
        if (!(l>>m>>real) || (custom && !(l>>signs)) || !std::ranges::is_permutation(signs,x))
            throw std::invalid_argument("Invalid pattern");
        auto [it,inserted]=patterns.emplace(std::pair{signs,m},real);
        if (!inserted && it->second!=real) throw std::invalid_argument("Conflicting pattern status");
    }
    if (patterns.empty() || !in.eof()) throw std::invalid_argument("Incomplete masks");
    std::vector<Sample> out;
    for (auto& [p,real]:patterns)
        out.push_back({"z13",0,real,p.first,Puzzle(p.first,p.second),""});
    return out;
}

std::vector<Sample> controls(Folder const& table) {
    std::ifstream in(table);
    std::string line,group,x;
    size_t i,whole,changed;
    if (!std::getline(in,line) || !line.starts_with("group\tposition\twhole\tchanged\tx"))
        throw std::invalid_argument("Missing control fields");
    std::vector<Sample> out;
    std::map<std::string,Reading> readings{{"z408", read_solution("z408")},{"z340",read_solution("z340")}};
    std::set<std::pair<std::string,size_t>> seen;
    while (std::getline(in,line)) {
        std::istringstream row(line);
        if (!(row>>group>>i>>whole>>changed>>x) || !i || whole>1 || i+12>readings.at(group).size())
            throw std::invalid_argument("Bad control");
        if (!seen.emplace(group,i).second) continue;
        auto v=readings.at(group).window(i-1,width);
        if (v.literal!=x) throw std::invalid_argument("Control alignment mismatch");
        for (auto& q:selections(v.cipher,x)) out.push_back({group,i,whole,v.cipher,std::move(q),x});
    }
    if (!in.eof() || seen.size()!=readings.at("z408").size()+readings.at("z340").size()-24)
        throw std::invalid_argument("Incomplete controls");
    return out;
}

void report(Folder const& inputs, Folder const& terms, Folder const& masks, Folder const& old, Folder const& dir) {
    std::filesystem::create_directories(dir);
    auto cases=controls(old);
    auto real=targets(masks);
    cases.insert(cases.end(),real.begin(),real.end());
    auto dict=compile(inputs,terms,dir);
    language::Sources corpus(inputs);
    language::Model en(corpus.train),au(corpus.letters);
    auto literal=[](std::string id) {
        auto r=read_solution(id);
        return r.window(0,r.size()).literal;
    };
    auto x=literal("z408"),y=literal("z340");
    language::Model one({x}),two({y}),both({x,y});
    std::vector<Result> results(cases.size());
    std::cerr<<cases.size()<<" masks\n";
    #pragma omp parallel for schedule(dynamic,1)
    for (size_t i=0;i<cases.size();++i) {
        auto& s=cases[i];
        auto& model=s.id=="z13"?both:s.id=="z408"?two:one;
        results[i]=evaluateCase(s.q,{en,au,model},dict,s.truth);
    }
    std::ofstream f(dir/"ranks.tsv");
    f << "source\tstart\twholeOrExact\tsigns\thidden\tmask\ttruth\tmode\texact\tadmitted\ttruthEdits\tfirst\tlast"
         "\twinner\tbestEdits\tbestLog\tlogMass\ttail\ttrials\n" << std::setprecision(15);
    for (size_t i=0;i<cases.size();++i) {
        auto& s=cases[i];
        auto& r=results[i];
        constexpr std::array<View,7> types{"early","earlyLimited","union","unionLimited","brown","author","peer"};
        for (size_t j=0;j<types.size();++j) {
            auto& z=r.ranks[j];
            f<<s.id<<'\t'<<s.position<<'\t'<<s.whole<<'\t'<<s.key<<'\t'<<s.q.unknown<<'\t'<<s.q.text
             <<'\t'<<(s.truth.empty()?"-":s.truth)<<'\t'<<types[j]<<'\t'<<z.literal<<'\t'<<z.admitted;
            if (s.truth.empty() || r.answer[j].edits>1) f<<"\t-\t-\t-";
            else {
                if (!z.ties) throw std::logic_error("Known answer not enumerated");
                f<<'\t'<<r.answer[j].edits<<'\t'<<z.lower+1<<'\t'<<z.lower+z.ties;
            }
            if (z.admitted==0) f<<"\t-\t-\t-";
            else f<<'\t'<<z.winner<<'\t'<<z.current.edits<<'\t'
                  <<(j<4 ? -z.current.cost : std::log(-z.current.cost));
            if (j<4) f<<"\t-\t-\t-\n";
            else f<<'\t'<<std::log(r.mass[j-4])<<'\t'<<r.tail[j-4]<<'\t'<<r.trials<<'\n';
        }
    }
    if (!f.flush()) throw std::runtime_error("Failed to write results");
}
}

int main(int argc,char** argv) {
    if (argc!=6) return 2;
    attestation::visible::report(argv[1],argv[2],argv[3],argv[4],argv[5]);
}
