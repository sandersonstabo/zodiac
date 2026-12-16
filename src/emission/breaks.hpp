#pragma once

#include "boundary.hpp"
#include "phrases.hpp"

#include <map>
#include <memory>
#include <sstream>

namespace emission::phrases {
struct Endings {
    Extensions observations,last,both;
    std::uint64_t letters{},words{};

    void add(TokenText const& doc) {
        if (doc.starts.empty()) return;
        size_t next=0;
        unsigned marks=0;
        letters+=doc.text.size();
        words+=doc.starts.size();
        for (unsigned j=0;j<doc.text.size();++j) {
            bool first=next<doc.starts.size() && doc.starts[next]==j;
            marks=(marks<<1)|unsigned(first);
            next+=first;
            bool final=next==doc.starts.size()?j+1==doc.text.size():j+1==doc.starts[next];
            unsigned id=0,power=1;
            for (unsigned k=0;k<std::min(4u,j+1);++k) {
                id+=(doc.text[j-k]-'A')*power;
                ++observations.freq[k+1][id];
                if (final) {
                    ++last.freq[k+1][id];
                    if ((marks>>k)&1) ++both.freq[k+1][id];
                }
                power*=26;
            }
        }
    }

    double probability(Starts const& starts,unsigned length,unsigned id,bool whole) const {
        if (!letters || !length || length>4) throw std::invalid_argument("Invalid ending");
        double p=double(words)/letters;
        unsigned extent=26;
        for (unsigned k=1;k<=length;++k) {
            unsigned suffix=id%extent;
            p=(last.freq[k][suffix]+8*p)/(observations.freq[k][suffix]+8.);
            extent*=26;
        }
        if (whole) p=(both.freq[length][id]+8*p)/(starts.boundary.freq[length][id]+8.);
        return p;
    }
};

struct Breaks {
    struct Entry {
        std::uint64_t x,y,canonical;
    };
    std::map<Text,Entry> masks;
    Entry omitted{};
    std::unique_ptr<Bounds> continuous,start,after,stop,whole;

    static std::map<Text,Entry> parse(std::istream& file,bool paired) {
        Text id,line;
        std::map<Text,Entry> values;
        std::getline(file,line);
        while (std::getline(file,line)) {
            std::istringstream row(line);
            Entry item{};
            if (!(row>>id>>item.x>>item.y) || (paired && !(row>>item.canonical)))
                throw std::invalid_argument("Incomplete boundary row");
            if (!paired) item.canonical=item.y;
            row>>std::ws;
            if (!row.eof()) throw std::invalid_argument("Unexpected boundary field");
            if (!values.emplace(id,item).second) throw std::invalid_argument("Repeated boundary row");
        }
        if (!file.eof() || values.empty()) throw std::invalid_argument("Invalid boundary table");
        return values;
    }

    Breaks(language::Path const& source,Text const& corpus,language::Path const& path,Text const& mode,bool paired=false) {
        std::ifstream file(path);
        masks=parse(file,paired);
        if (mode=="omitX") omitted.x=31;
        else if (mode=="omitY") omitted.y=std::uint64_t(31)<<25;
        else if (mode!="start" && mode!="edges" && mode!="cue") throw std::invalid_argument("Unexpected boundary type");
        Endings general,author;
        Training train(source,corpus,[&](TokenText const& doc,bool early) {
            (early?author:general).add(doc);
        });
        language::Model g(train.sources.train),a(train.sources.letters);
        linkage::Model p(g,a,5,.25);
        continuous=std::make_unique<Bounds>(p);
        train.condition(p,g,a,false,.25);
        start=std::make_unique<Bounds>(p);
        if (mode=="cue") {
            train.condition(p,g,a,true,.25);
            after=std::make_unique<Bounds>(p);
        }
        if (mode=="start") return;
        for (bool shortPart:{false,true}) {
            linkage::Model endings(26,4);
            for (unsigned len=1;len<=4;++len) {
                auto& t=endings.probabilities[len];
                for (unsigned i=0;i<t.size();++i) {
                    t[i]=.75*general.probability(train.common,len,i,shortPart)
                        +.25*author.probability(train.author,len,i,shortPart);
                }
            }
            (shortPart?whole:stop)=std::make_unique<Bounds>(endings);
        }
    }

    Reading model(Text const& id,bool x,bool normalize=false) const {
        auto m=masks.at(id);
        auto bits=x?m.x:(normalize?m.canonical:m.y);
        if (x && after && !(bits&1)) throw std::invalid_argument("Unknown X opening");
        Reading result(*continuous,x && after?*after:*start,stop.get(),whole.get(),bits);
        result.omit=x?omitted.x:omitted.y;
        return result;
    }
};
}
