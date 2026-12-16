import Zodiac.Covering.Links
import Zodiac.Counting.Product

namespace Zodiac.Panel

open Rotation Covering Clues Counting Multiplicity Partial

def outer := alphabet.filter fun a => !units.contains a
def extendBy (s : String) := outer ++ s.toList
def exceptFor (s : String) := alphabet.filter fun a => !s.toList.contains a

structure Menu where
  a : Word
  e : Word
  n : Word
  z : Word
  k : Word
  m : Word
  hook : Word
  deriving DecidableEq, Repr

def Menu.get (b : Menu) : Char → Word
  | 'A' => b.a
  | 'E' => b.e
  | 'N' => b.n
  | 'z' => b.z
  | '0' => outer
  | 'K' => b.k
  | 'M' => b.m
  | _ => b.hook

abbrev Rule := Spot × Menu

def centers : List Rule :=
  [⟨(0,0),⟨outer,alphabet,outer,alphabet,alphabet,outer,alphabet⟩⟩,
   ⟨(10,17),⟨extendBy "R",exceptFor "AR",extendBy "R",exceptFor "AR",exceptFor "AR","R".toList,alphabet⟩⟩]

def arms : List Rule :=
  [⟨(10,23),⟨extendBy "ER","E".toList,extendBy "R",exceptFor "AHR",exceptFor "AHR","R".toList,alphabet⟩⟩,
   ⟨(10,24),⟨extendBy "HR","H".toList,extendBy "R","S".toList,exceptFor "ACR","R".toList,alphabet⟩⟩,
   ⟨(10,25),⟨extendBy "CER","C".toList,extendBy "ER","E".toList,exceptFor "ANR","R".toList,alphabet⟩⟩,
   ⟨(10,26),⟨extendBy "HR","N".toList,extendBy "HR","H".toList,exceptFor "AIR","R".toList,alphabet⟩⟩,
   ⟨(10,27),⟨extendBy "CR","I".toList,extendBy "CR","C".toList,exceptFor "ARS","R".toList,alphabet⟩⟩,
   ⟨(15,7),⟨"C".toList,exceptFor "H",extendBy "H",exceptFor "H",exceptFor "H","H".toList,"N".toList⟩⟩,
   ⟨(15,23),⟨extendBy "E","E".toList,outer,exceptFor "H",exceptFor "H",outer,alphabet⟩⟩,
   ⟨(15,24),⟨extendBy "H","H".toList,outer,"S".toList,exceptFor "C",outer,alphabet⟩⟩,
   ⟨(15,25),⟨extendBy "CE","C".toList,extendBy "E","E".toList,exceptFor "N",outer,alphabet⟩⟩,
   ⟨(15,26),⟨extendBy "H","N".toList,extendBy "H","H".toList,exceptFor "I",outer,alphabet⟩⟩,
   ⟨(15,27),⟨extendBy "C","I".toList,extendBy "C","C".toList,exceptFor "S",outer,alphabet⟩⟩,
   ⟨(21,3),⟨extendBy "S","S".toList,outer,exceptFor "HN",exceptFor "HN",outer,"S".toList⟩⟩,
   ⟨(21,4),⟨"S".toList,"S".toList,extendBy "E",exceptFor "CN",exceptFor "CN",extendBy "E","E".toList⟩⟩,
   ⟨(22,8),⟨"N".toList,"N".toList,extendBy "C",exceptFor "AC",exceptFor "AC","C".toList,"I".toList⟩⟩,
   ⟨(23,3),⟨extendBy "S","A".toList,outer,"S".toList,exceptFor "HI",outer,"S".toList⟩⟩,
   ⟨(23,4),⟨"S".toList,"A".toList,extendBy "E","S".toList,exceptFor "CI",extendBy "E","E".toList⟩⟩,
   ⟨(24,8),⟨"N".toList,"I".toList,extendBy "C","N".toList,exceptFor "CD","C".toList,"I".toList⟩⟩]

def table := centers ++ arms

def Fits (k : Key Char) (b : Menu) := ∀ s ∈ inner, k s ∈ b.get s

def Distinct (k : Key Char) :=
  (∀ s ∈ "AENzKM[".toList, k s ≠ k '0') ∧
  k 'A' ≠ k 'N' ∧ k 'E' ≠ k 'N' ∧ k 'E' ≠ k 'M' ∧
  k 'z' ≠ k 'M' ∧ k 'K' ≠ k 'M' ∧
  (k 'N' = k 'M' ∨ k 'z' = k 'N' → k '[' ≠ k 'N')

def Eligible (k : Key Char) := ∃ p ∈ spots, Works k p

def Filtering : Prop :=
  ∀ k : Key Char, Eligible k ↔ Distinct k ∧ ∃ r ∈ table, Fits k r.2

def Separated : Prop :=
  ∀ rs ∈ [centers,arms], ∀ k : Key Char,
    ∀ p ∈ rs, ∀ q ∈ rs, Fits k p.2 → Fits k q.2 → p = q

def Count : Prop :=
  Size (Draw z13 Eligible) 23023311208

def CoreCount : Prop :=
  Size (Draw z13 (fun k => Eligible k ∧ Avoids k)) 21589303680

end Zodiac.Panel
