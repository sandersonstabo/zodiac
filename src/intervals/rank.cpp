#include "rank.hpp"
#include <iostream>
#include <sstream>

namespace intervals {

std::string score(std::string_view text, const Arrangement& real, const std::vector<Trial>& all,
        Pool subset, std::string_view name) {
    std::ostringstream out;
    std::vector<Trial> group;
    unsigned selected=all.size();
    for (const auto& t:all) if (member(t.sites,text,subset)) {
        if (mask(t.sites)==mask(real.shared)) selected=group.size();
        group.push_back(t);
    }
    if (selected>=group.size()) throw std::logic_error("Actual positions excluded");
    Family offsets(group.size(),selected), full(group.size(),selected);
    std::vector<Point> v(group.size());
    std::vector<unsigned> distribution(group.size()+1);
    unsigned reference=0;
    for (unsigned rule=0; rule<36; ++rule)
    for (unsigned mode=0; mode<8; ++mode)
    for (unsigned direction=0; direction<4; ++direction) {
        for (unsigned i=0; i<v.size(); ++i) {
            Point p{group[i].touched[rule],group[i].freedom[mode]};
            v[i]=p.orient(direction);
        }
        Rank r(v,distribution);
        unsigned key=32*rule+4*mode+direction;
        if (rule==14 && !direction && !mode) {
            reference=r.r(v[selected]);
            if (v[selected].m!=2 || v[selected].f!=38) throw std::logic_error("Mismatched definitions");
            if (subset==Pool::all && r.d(v[selected])!=25) throw std::logic_error("Wrong set count");
        }
        if (!mode && !direction) offsets.add(r,v,key);
        full.add(r,v,key);
        auto p=v[selected], truth=p.orient(direction);
        out<<name<<'\t'<<v.size()<<"\tcase\t"<<key<<'\t'<<rule/6+1<<'\t'<<rule%6+1
           <<'\t'<<mode<<'\t'<<direction<<'\t'<<truth.m<<'\t'<<truth.f<<'\t'
           <<r.d(p)<<'\t'<<r.r(p)<<"\t1\t"<<r.r(p)<<'\t'<<r.r(p)<<'\n';
    }
    auto finish=[&](const Family& f, std::string_view method) {
        auto j=f.leader;
        auto truth=Point{f.commonM,f.commonF}.orient(j%4);
        out<<name<<'\t'<<v.size()<<'\t'<<method<<'\t'<<j<<'\t'<<j/192+1<<'\t'<<(j/32)%6+1
           <<'\t'<<(j/4)%8<<'\t'<<j%4<<'\t'<<truth.m<<'\t'<<truth.f<<"\t-\t"
           <<f.best[selected]<<'\t'<<f.tests<<'\t'<<f.atMost(f.best[selected])<<'\t'<<f.atMost(reference)<<'\n';
    };
    finish(offsets,"offsets");
    finish(full,"all");
    return out.str();
}
}

int main() {
    using namespace intervals;
    std::string z=read_pattern("z32").symbols;
    auto real=recorded(read_pattern("z13").symbols,z);
    Matches table(real.large);
    std::vector<Layers> layers;
    for (unsigned a=8; a<=13; ++a)
    for (unsigned b=7; b<=12; ++b) layers.emplace_back(a,b);
    std::vector<Trial> records;
    siteSets([&](Sites s) {
        if (!(mask(s)&mask(real.large))) records.push_back({s,table.score(s),{}});
    });
    #pragma omp parallel for schedule(static)
    for (auto& x:records) for (unsigned j=0; j<36; ++j) x.touched[j]=layers[j].minimum(x.sites);
    std::array pools{Pool::all,Pool::mixed,Pool::fixed,Pool::rows,Pool::narrow};
    std::array labels{"any","mixed","fixed","rows","narrow"};
    std::array<std::string,5> output{};
    #pragma omp parallel for schedule(dynamic)
    for (unsigned j=0; j<pools.size(); ++j) output[j]=score(z,real,records,pools[j],labels[j]);
    std::cout<<"population\tsize\tmethod\tindex\textra_r\textra_i\tmode\tdirection\tminimum\tfree\tdominators\trank\ttests\tat_best\tat_reference\n";
    for (auto& lines:output) std::cout<<lines;
}
