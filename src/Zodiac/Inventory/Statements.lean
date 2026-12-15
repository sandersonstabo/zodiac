import Zodiac.Alphabet.Statements

namespace Zodiac.Inventory

open Rotation Alphabet

abbrev Pattern := List Word

def pattern {α : Type} [DecidableEq α] (k : Key α) : Pattern :=
  (z13.eraseDups.map k).eraseDups.map fun a => project k a z13.eraseDups

def price (g : Pattern) :=
  3 - (g.contains ['[']).toNat -
  (g.contains ['E'] || g.contains ['z'] || g.contains ['K'] || g.contains ['K','[']).toNat

def minimumAt (k : Key (Fin 26)) (n : Nat) : Prop :=
  Budget k n ∧ ∀ m, Budget k m → n ≤ m

def Census : Prop :=
  ∃ all one two three : List Pattern,
    all.Nodup ∧ one.Nodup ∧ two.Nodup ∧ three.Nodup ∧
    all.length = 255 ∧ one.length = 34 ∧ two.length = 131 ∧ three.length = 65 ∧
    (∀ p, p ∈ all ↔ ∃ k : Key (Fin 26), Solo k ∧ pattern k = p) ∧
    (∀ p, p ∈ one ↔ ∃ k, minimumAt k 1 ∧ pattern k = p) ∧
    (∀ p, p ∈ two ↔ ∃ k, minimumAt k 2 ∧ pattern k = p) ∧
    (∀ p, p ∈ three ↔ ∃ k, minimumAt k 3 ∧ pattern k = p) ∧
    (∀ p, p ∈ one ++ two ++ three ↔ ∃ k : Key (Fin 26), Extendable k ∧ pattern k = p) ∧
    (one ++ two ++ three).Nodup

def TightBound : Prop :=
  (∀ k : Key (Fin 9), Extendable k ↔ Solo k ∧ ObeysTriples k) ∧
    (∃ k : Key (Fin 8), Solo k ∧ ObeysTriples k ∧ ¬ Extendable k)

end Zodiac.Inventory
