#pragma once

#include "../linkage/model.hpp"

namespace emission {
struct TokenText {
    std::string text;
    std::vector<unsigned> starts;

    void token(std::string_view raw) {
        auto first=text.size();
        language::append_letters(text,raw);
        if (text.size()!=first) starts.push_back(first);
    }

    explicit TokenText(std::istream& stream,bool tagged=false) {
        std::string name;
        while (stream>>name) {
            auto end=tagged?name.rfind('/'):name.npos;
            if (tagged && end==name.npos) throw std::invalid_argument("Missing tag in Brown text");
            token(std::string_view(name).substr(0,end));
        }
        if (!stream.eof()) throw std::runtime_error("Incomplete tokenized text");
    }

    explicit TokenText(std::string_view line) {
        size_t pos=0;
        while (pos<line.size()) {
            auto end=line.find(' ',pos);
            token(line.substr(pos,end-pos));
            if (end==line.npos) break;
            pos=end+1;
        }
    }

    bool follows(unsigned i,std::string_view word) const {
        return i>0 && starts[i]-starts[i-1]==word.size() &&
            std::string_view(text).substr(starts[i-1],word.size())==word;
    }
};

struct Extensions {
    std::array<std::vector<unsigned>,5> freq;
    Extensions() {
        for (int j=1;j<=4;++j) freq[j].resize(linkage::cells(26,j));
    }

    void add(std::string_view fragment) {
        unsigned id=0;
        for (unsigned i=0;i<4 && i<fragment.size();++i) {
            id=id*26+fragment[i]-'A';
            ++freq[i+1][id];
        }
    }

    unsigned count(std::string_view x) const {
        if (x.empty() || x.size()>4) throw std::invalid_argument("Unsupported prefix length");
        unsigned id=0;
        for (char c:x) id=id*26+c-'A';
        return freq[x.size()].at(id);
    }

    double blend(unsigned len,unsigned id,double prior) const {
        auto first=freq[len].data()+id/26*26;
        return (freq[len][id]+8*prior)/(8.+std::accumulate(first,first+26,0u));
    }
};

struct Starts {
    Extensions boundary,verb;
    unsigned suffix{},precedingH{},standalone{},his{};
    void add(TokenText const& doc,std::string const& reference) {
        if (doc.text!=reference) throw std::invalid_argument("Tokenization changed the training letters");
        auto letters=std::string_view(doc.text);
        for (unsigned i=0;i<doc.starts.size();++i) {
            unsigned at=doc.starts[i];
            auto sample=letters.substr(at);
            bool is=doc.follows(i,"IS");
            boundary.add(sample);
            if (is) verb.add(sample);
            if (at>=2 && letters.substr(at-2,2)=="IS" && sample.starts_with("ARM")) {
                ++suffix;
                precedingH+=at>=3 && letters[at-3]=='H';
                standalone+=is;
                his+=doc.follows(i,"HIS");
            }
        }
    }
    double probability(unsigned length,unsigned id,double prior,bool condition) const {
        double start=boundary.blend(length,id,prior);
        return condition?verb.blend(length,id,start):start;
    }
};

struct Training {
    language::Sources sources;
    Starts author,common;

    Training(language::Path const& path,std::string const& reference)
        :Training(path,reference,[](TokenText const&,bool){}) {}

    template<typename F>
    Training(language::Path const& path,std::string const& reference,F inspect):sources(path) {
        auto learn=[&](TokenText const& doc,bool early,std::string const& text){
            (early?author:common).add(doc,text);
            inspect(doc,early);
        };
        size_t id=0;
        if (reference=="books") {
            sources.train=language::general(path);
            std::ifstream in(path/"general-words.txt");
            std::string line;
            while (std::getline(in,line)) learn(TokenText(line),false,sources.train.at(id++));
        } else if (reference=="brown") {
            std::ifstream all(path/"brown"/"cats.txt");
            std::string name,category;
            unsigned i=0;
            while (all>>name>>category) {
                if (++i%5==0) continue;
                std::ifstream doc(path/"brown"/name);
                learn(TokenText(doc,true),false,sources.train.at(id++));
            }
        } else throw std::invalid_argument("Unknown source");
        if (id!=sources.train.size()) throw std::runtime_error("Missing word boundaries");
        id=0;
        for (auto name:language::earlyFiles) {
            std::ifstream doc(path/"letters"/name);
            learn(TokenText(doc),true,sources.letters.at(id++));
        }
    }

    void condition(linkage::Model& p,language::Model const& g,language::Model const& a,
                   bool after,double mix) const {
        if (p.degree!=5 || p.base!=26 || mix<0 || mix>1) throw std::invalid_argument("Invalid boundary model");
        for (unsigned len=1;len<=4;++len) {
            auto& table=p.probabilities[len];
            for (unsigned i=0;i<table.size();++i) {
                auto id=i/26;
                std::array<char,4> text{};
                for (unsigned j=len-1;j>0;--j) {
                    text[j-1]='A'+id%26;
                    id/=26;
                }
                std::string_view context(text.data(),len-1);
                auto c=char('A'+i%26);
                table[i]=(1-mix)*common.probability(len,i,g.probability(context,c),after)+
                         mix*author.probability(len,i,a.probability(context,c),after);
            }
        }
        p.validate();
    }

    linkage::Model fitted(bool after) const {
        language::Model g(sources.train),a(sources.letters);
        linkage::Model p(g,a,5,.25);
        condition(p,g,a,after,.25);
        return p;
    }
};
}
