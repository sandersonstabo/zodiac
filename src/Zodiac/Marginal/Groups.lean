import Zodiac.Marginal.Stencil

namespace Zodiac.Marginal

open Rotation Counting

def injective (v : PairChoice) := SimpleOn z13 v.key ∧ v.plain ⊆ Partial.alphabet

def missing (v : PairChoice) : Word := [v.right.a,v.left.b,v.left.c]

def selection (source : Word) (k : Nat) (w : Word) :=
  w ⊆ source ∧ w.Nodup ∧ w.length = k

def available (s : Word) := Partial.alphabet.filter fun c => !s.contains c

def Decomposition : Prop :=
  ∀ v : PairChoice, injective v ↔
    selection Partial.alphabet 5 (stencil v) ∧ selection (available (stencil v)) 3 (missing v)

def AllGroups : Prop :=
  Size (selection Partial.alphabet 5) 7893600 ∧
  (∀ s, selection Partial.alphabet 5 s →
    Size (fun w => ∃ v, injective v ∧ stencil v = s ∧ v.plain = w) 7980) ∧
  Size (fun w => ∃ v, injective v ∧ v.plain = w) 62990928000

end Zodiac.Marginal
