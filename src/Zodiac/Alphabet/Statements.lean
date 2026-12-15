import Zodiac.Rotation.Statements

namespace Zodiac.Alphabet

open Rotation

def classOf {α : Type} [DecidableEq α] (k : Key α) (c : Char) :=
  project k (k c) z13.eraseDups

def hookAlone {α : Type} [DecidableEq α] (k : Key α) : Bool :=
  classOf k '[' == ['[']

def spareClass {α : Type} [DecidableEq α] (k : Key α) : Bool :=
  classOf k 'E' == ['E'] || classOf k 'z' == ['z'] ||
  classOf k 'K' == ['K'] || classOf k 'K' == ['K','[']

def required {α : Type} [DecidableEq α] (k : Key α) : Nat :=
  3 - (hookAlone k).toNat - (spareClass k).toNat

def Completion {α : Type} [DecidableEq α] (k next : Key α) (extra : List α) : Prop :=
  (∀ c ∈ z13, next c = k c) ∧ Cycling next ∧
  ∀ c ∈ z32, next c ∈ z13.map k ∨ next c ∈ extra

def Budget {α : Type} [DecidableEq α] (k : Key α) (n : Nat) : Prop :=
  ∃ next extra, extra.length ≤ n ∧ Completion k next extra

def ExactCost : Prop :=
  ∀ (k : Key (Fin 26)) (n : Nat),
    Budget k n ↔ Solo k ∧ ObeysTriples k ∧ required k ≤ n

def SixNeeded : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : Key α), Cycling k →
    (['A','N','0','C','O','W'].map k).Nodup

def SixEnough : Prop := ∃ k : Key (Fin 6), Cycling k

def ThreeNeeded : Prop :=
  ∃ k : Key (Fin 26), Budget k 3 ∧ ¬ Budget k 2

end Zodiac.Alphabet
