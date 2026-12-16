#include "leaders.hpp"
#include "boundary.hpp"
#include "../runs/projected.hpp"

#include <iomanip>
#include <iostream>
#include <map>

namespace {
using namespace emission;
using Inventory = runs::window::Inventory;
using Flags = std::uint64_t;
using Row = std::array<unsigned,26>;
using Word = std::string;

struct Table {
    std::vector<Row> transitions;
    std::vector<Flags> labels;
    unsigned start;

    explicit Table(Word const& file) {
        std::ifstream in(file);
        std::vector<std::array<Flags,26>> data;
        Word header;
        if (!std::getline(in,header)) throw std::invalid_argument("Missing state file");
        Flags first;
        while (in>>first) {
            data.emplace_back();
            data.back()[0]=first;
            for (unsigned c=1;c<26;++c)
                if (!(in>>data.back()[c])) throw std::invalid_argument("Invalid row");
        }
        if (!in.eof() || data.size()<2) throw std::invalid_argument("Invalid state file");
        transitions.resize(data.size());
        start=data.size()-1;
        std::vector<int> depth(data.size(),-1);
        depth[start]=0;
        std::map<Flags,unsigned> indices{{0,0}};
        labels.push_back(0);
        for (size_t i=start;i;i--) {
            if (depth[i]<0) throw std::invalid_argument("Unreachable state");
            for (unsigned c=0;c<26;++c) {
                Flags dest=data[i][c];
                if (!dest) continue;
                if (depth[i]==7) {
                    auto [it,newEntry]=indices.emplace(dest,indices.size());
                    if (newEntry) labels.push_back(dest);
                    transitions[i][c]=it->second;
                } else {
                    if (dest>=i || (depth[dest]!=-1 && depth[dest]!=depth[i]+1))
                        throw std::invalid_argument("Incorrect depth");
                    depth[dest]=depth[i]+1;
                    transitions[i][c]=dest;
                }
            }
        }
        for (auto v:data[0]) if (v) throw std::invalid_argument("Invalid empty state");
    }
};

struct Summary {
    std::uint64_t count{};
    double mass{}, maximum{};
    Word first;
    Word mismatch;
    void add(Summary const& other) {
        if (!other.mismatch.empty()) throw std::logic_error("Disagreement on "+other.mismatch);
        count+=other.count;
        mass+=other.mass;
        if (maximum<other.maximum || (maximum==other.maximum && other.first<first)) {
            first=other.first;
            maximum=other.maximum;
        }
    }
};
using Panel=std::vector<Summary>;

struct Walker {
    Table const& table;
    Factorization const& f;
    Inventory const& stock;
    bool pad;
    bool six;
    unsigned alphabet;
    std::array<unsigned,6> choices;
    Assignment key{};

    Walker(Table const& t,Factorization const& model,Inventory const& stock,bool pad,bool six):
        table(t),f(model),stock(stock),pad(pad),six(six),
        alphabet(pad?(1u<<26)-1:((1u<<26)-1)^stock.absent),
        choices{stock.closed,stock.multiple,alphabet,stock.multiple,alphabet,six?stock.multiple:alphabet} {}

    void finish(unsigned state,unsigned used,Panel& out) const {
        auto const& lookup=table.transitions;
        auto p=f.evaluate(key);
        auto free=alphabet&~used;
        auto leading=(1u<<key[0])|(1u<<key[1])|(1u<<key[3])|(1u<<key[5]);
        auto demand=leading&~(six?0u:1u<<key[5]);
        auto block=unsigned(bool(demand&runs::window::bit('D')))<<2;
        for (auto mask=free;mask;mask&=mask-1) {
            unsigned e=std::countr_zero(mask);
            auto rest=free^(1u<<e);
            auto mid=leading|(1u<<key[2])|(1u<<e);
            auto next=lookup[state][e];
            auto scale=p.scale*p.variable[0][e];
            auto open=stock.closed&~mid;
            auto single=(stock.lone|(pad?stock.absent:0))&rest;
            for (auto tail=rest;tail;tail&=tail-1) {
                unsigned h=std::countr_zero(tail);
                auto bit=1u<<h;
                if (!(open || (single&~bit))) continue;
                auto occupied=used|(1u<<e)|bit;
                auto conflict=block|unsigned(bool(occupied&runs::window::bit('C')))|
                    (unsigned(bool(occupied&runs::window::bit('H')))<<1);
                auto index=lookup[next][h];
                auto& total=out[index*8+conflict];
                {
                    runs::window::Slots values{1u<<key[0],1u<<e,1u<<key[1],1u<<key[2],1u<<key[3],
                        1u<<key[5],1u<<key[4],1u<<h};
                    auto guess=runs::window::replacements(stock,pad,six,values);
                    auto observed=table.labels[index];
                    if ((conflict && guess.n!=bool(observed&(1ull<<17))) ||
                        (bool(observed&(1ull<<11))!=!(conflict&3)) || guess.c!=bool(observed&(1ull<<18)) ||
                        guess.h!=bool(observed&(1ull<<19))) {
                        total.mismatch=leaders::text(f,key,e,h);
                    }
                }
                auto value=scale*p.variable[1][h];
                ++total.count;
                total.mass+=value;
                if (value>=total.maximum) {
                    auto text=leaders::text(f,key,e,h);
                    if (value>total.maximum || text<total.first) {
                        total.first=std::move(text);
                        total.maximum=value;
                    }
                }
            }
        }
    }

    template<unsigned I>
    void search(unsigned state,unsigned used,Panel& out) {
        if constexpr (I==6) finish(state,used,out);
        else {
            for (unsigned s=choices[I]&~used;s;s&=s-1) {
                unsigned b=std::countr_zero(s);
                key[I]=b;
                search<I+1>(table.transitions[state][b],used|(1u<<b),out);
            }
        }
    }

    Panel run() const {
        std::vector<Panel> per(26*26);
        #pragma omp parallel for schedule(dynamic,1)
        for (unsigned i=0;i<26*26;++i) {
            unsigned a=i/26,b=i%26;
            if (a==b || !(choices[0]&(1u<<a)) || !(choices[1]&(1u<<b))) continue;
            Walker trial=*this;
            trial.key[0]=a;
            trial.key[1]=b;
            per[i].resize(table.labels.size()*8);
            trial.search<2>(table.transitions[table.transitions[table.start][a]][b],(1u<<a)|(1u<<b),per[i]);
        }
        Panel out(table.labels.size()*8);
        for (auto const& row:per)
            for (unsigned i=0;i<row.size();++i) out.at(i).add(row[i]);
        return out;
    }
};

runs::Alphabet stockFor(Word const& name) {
    runs::Alphabet out{};
    auto profile=Solution(name);
    std::copy(profile.capacity.begin(),profile.capacity.end(),out.begin());
    return out;
}
}

int main(int argc,char** argv) {
    if (argc!=5) throw std::invalid_argument("Expected corpus, span, context and state directory");
    int span=std::stoi(argv[2]);
    Word context=argv[3];
    if (context!="reset" && !(context=="after" && span==5)) throw std::invalid_argument("Invalid context");
    auto model=context=="reset"?linkage::model("build/inputs",argv[1],span):Training("build/inputs",argv[1]).fitted(true);
    Factorization f(model,read_pattern("z13").symbols,"ANz0MK","E[");
    if (f.base!=26 || f.alphabet!="ANz0MKE[" || f.signs!="AENz0K0M0[NAM") throw std::logic_error("Wrong order");
    Inventory stock(stockFor("z408"),stockFor("z340"));
    std::cout<<"model\tpad\twidth\tevents\tconflicts\treadings\tmass\tfirst\tweight\n"<<std::setprecision(17);
    for (int pad:{0,1}) for (int width:{5,6}) {
        Table table(Word(argv[4])+"/states-"+std::to_string(pad)+"-"+std::to_string(width)+".tsv");
        Walker search(table,f,stock,pad,width==6);
        auto panel=search.run();
        for (size_t i=0;i<panel.size();++i) if (auto& s=panel[i];s.count) {
            if (!std::isfinite(s.mass) || s.maximum<=0 || s.mass<s.maximum ||
                bool(table.labels[i/8]&1)!=(i%8==0)) throw std::logic_error("Projection conflict");
            std::cout<<argv[1]<<span<<'-'<<context<<'\t'<<pad<<'\t'<<width<<'\t'<<table.labels[i/8]<<'\t'
                     <<i%8<<'\t'<<s.count<<'\t'<<s.mass<<'\t'<<s.first<<'\t'<<s.maximum<<'\n';
        }
    }
}
