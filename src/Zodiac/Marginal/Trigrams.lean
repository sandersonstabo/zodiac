import Zodiac.Marginal.Windows

namespace Zodiac.Marginal

open Rotation

structure TripleWord where
  a : Char
  b : Char
  c : Char

structure PairChoice where
  left : TripleWord
  right : TripleWord
  e : Char
  hook : Char

def PairChoice.key (v : PairChoice) : Char → Char
  | 'A' => v.right.b
  | 'E' => v.e
  | 'N' => v.right.a
  | 'z' => v.left.a
  | '0' => v.left.b
  | 'K' => v.left.c
  | 'M' => v.right.c
  | _ => v.hook

def PairChoice.plain (v : PairChoice) : List Char :=
  [v.right.b,v.e,v.right.a,v.left.a,v.left.b,v.left.c,v.left.b,v.right.c,v.left.b,
    v.hook,v.right.a,v.right.b,v.right.c]

def extract (key : Char → Char) : PairChoice :=
  ⟨⟨key 'z',key '0',key 'K'⟩,⟨key 'N',key 'A',key 'M'⟩,key 'E',key '['⟩

def BlockParameterization : Prop :=
  (∀ v : PairChoice, extract v.key = v ∧ z13.map v.key = v.plain) ∧
  (∀ key, (extract key).plain = z13.map key) ∧
  (∀ u v : PairChoice, u.plain = v.plain → u = v)

abbrev Language := List Char → Char → Nat

def factor (p : Language) (k : Nat) (cue xs : List Char) (j : Nat) :=
  p ((cue ++ xs.take j).reverse.take k).reverse (xs[j]?.getD ' ')

def messageMass (p : Language) (k : Nat) (cue : List Char) (signs : PairChoice → Nat) (v : PairChoice) :=
  signs v * ((List.range 13).map (factor p k cue v.plain)).prod

def CueEffect : Prop :=
  ∀ (p : Language) (k : Nat), k ≤ 4 →
  ∀ (signs : PairChoice → Nat) (v : PairChoice) (h : Char) (a b : List Char),
    messageMass p k a signs v * messageMass p k b signs {v with hook := h} =
    messageMass p k b signs v * messageMass p k a signs {v with hook := h}

end Zodiac.Marginal
