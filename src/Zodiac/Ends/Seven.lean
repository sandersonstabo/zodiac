import Zodiac.Ends.Five

namespace Zodiac.Ends

open Rotation Counting

def insertsN := ((inserts 'N' ['0','0','0']).flatMap (inserts 'N')).eraseDups
def variantsM := insertsN.flatMap (inserts 'M')
def seven := variantsM.flatMap (inserts 'K')

def chooseSeven (x : Word) := [2,4,5,6,7,8,9].map fun i => x.getD i ' '

def putSeven : Word → Word
  | [a,b,c,d,e,f,g] => ['A','E',a,'z',b,c,d,e,f,g,'[','A','M']
  | _ => []

def exactInput (x : Word) := ∃ r, lines x r

def onlyFive (s : Word) := (putSeven s).eraseDups.drop 6 == "M[".toList

def fiveNear (s : Word) := onlyFive s && s.head? == some 'N'

def CountFive : Prop :=
  Size exactInput 164 ∧ Size (fun x => exactInput x ∧ follows x.eraseDups) 54 ∧
  ∀ x, exactInput x → (follows x.eraseDups ↔ x.getD 2 ' ' = 'N')

end Zodiac.Ends
