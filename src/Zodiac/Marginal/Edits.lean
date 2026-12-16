import Zodiac.Marginal.Simple
import Zodiac.Distance.Statements
import Zodiac.Partial.Statements

namespace Zodiac.Marginal

open Rotation Counting

def pool := Partial.alphabet.filter fun x => x ∉ "NOMAT".toList

def changed (front : Bool) (x e h : Char) : PairChoice :=
  if front then ⟨⟨x,'O','T'⟩,⟨'M','A','N'⟩,e,h⟩
  else ⟨⟨'N','O','T'⟩,⟨'M','A',x⟩,e,h⟩

def proper (v : PairChoice) := SimpleOn z13 v.key ∧ v.plain ⊆ Partial.alphabet ∧ blockCost v ≤ 1

def validTriple (u : Word) := u ⊆ pool ∧ u.Nodup ∧ u.length = 3

def spelled (front : Bool) (u : Word) : Word :=
  match u with
  | [x,e,h] => (changed front x e h).plain
  | _ => []

def ExactRepairs : Prop :=
  ∀ v : PairChoice, proper v ↔
    ∃ front x e h, validTriple [x,e,h] ∧ v = changed front x e h

def CountRepairs : Prop :=
  Size (fun w => ∃ v, proper v ∧ v.plain = w) 15960

end Zodiac.Marginal
