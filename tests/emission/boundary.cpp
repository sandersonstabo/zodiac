#include "../../src/emission/boundary.hpp"
#include <cassert>
#include <sstream>
#include <iostream>

using namespace emission;

int main() {
    std::istringstream raw("His/pp$ arm/nn ,/, is/bez A/at rm/nns now/rb This/dt is/bez another/dt word/nn");
    TokenText doc(raw,true);
    Starts counts;
    counts.add(doc,"HISARMISARMNOWTHISISANOTHERWORD");
    assert(counts.boundary.count("ARM")==2 && counts.verb.count("ARMN")==1);
    assert(counts.suffix==2 && counts.his==1 && counts.standalone==1);
    assert(counts.verb.count("A")==2 && counts.verb.count("ANOT")==1);
    assert(counts.verb.count("AR")==1 && counts.verb.count("WORD")==0);
    auto p=counts.probability(1,0,.125,false);
    assert(std::abs(p-4./18)<1.e-14);
    assert(std::abs(counts.probability(1,0,.125,true)-(2+8*p)/10)<1.e-14);
    Starts shortText;
    shortText.add(TokenText("IS     A  IS"),"ISAIS");
    assert(shortText.verb.count("A")==1 && shortText.verb.count("AIS")==1);
    assert(shortText.verb.count("AISA")==0);
    assert(shortText.probability(3,26*26*25,.25,true)==.25);
    std::cout<<"Word-start conditioning checked on tags, short documents and a shared word suffix\n";
}
