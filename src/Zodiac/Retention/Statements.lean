import Zodiac.Conjunction.Pins
import Zodiac.Overlap.Statements
import Zodiac.Rotation.Exclusions

namespace Zodiac.Retention

open Rotation Runs Window Overlap

set_option maxRecDepth 32768
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {α : Type} [DecidableEq α] {f : Key α} {k : Key Char} {p : SizeProfile}
variable {x y z t w : Word} {a b c : Char} {i j n : Nat} {pad extend : Bool}

def sampled (x : Word) := ∀ c : Char, x.count c ≤ z13.count c

def links (k : Key α) := k 'A' = k 'C' ∧ k 'N' = k 'L' ∧ k '0' = k 'P'

def occurs (y : Word) := 'C' ∈ y ∧ 'L' ∈ y ∧ 'P' ∈ y

def limited (x : Word) :=
  x.count 'A' ≤ 1 ∧ x.count 'N' ≤ 1 ∧ x.count '0' ≤ 1

def CountLimit : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : Key α) x y, sampled x → occurs y → links k → joint x y k →
    limited x ∧ x.length ≤ 9 ∧ (x.length = 9 → x.count 'M' = 2)

def Nine : Prop :=
  ∃ x, x.Sublist z13 ∧ x.length = 9 ∧
    ∃ k, alphabetic k ∧ simple k ∧ run k 0 25 6 ∧ joint x z32 k

def fitsOn (x : Word) (k : Key Char) (p : SizeProfile) :=
  ∀ a, ∃ v : Word, v.Nodup ∧ v.length = p a ∧
    Fragment v (project k a x) ∧ Fragment v (project k a z32)

def Period : Prop :=
  ∀ k p, simple k → fits k p → ∀ x, x ⊆ z13 →
    (fitsOn x k p ↔ ∀ c ∈ x, 1 < x.count c → p (k c) = 1)

def both (x : Word) (k : Key Char) (pad : Bool) :=
  fitsOn x k (small pad) ∧ fitsOn x k (large pad)

def Rule : Prop :=
  ∀ k extend pad, simple k → run k 0 25 (width extend) → fits k (small pad) →
    fits k (large pad) → ∀ x, sampled x →
    (both x k pad ↔ limited x ∧ (1 < x.count 'M' → small pad (k 'M') = 1 ∧ large pad (k 'M') = 1))

def conjunctionShape (form : Option Char) (pad : Bool) (k : Key Char) :=
  form ∈ Conjunction.menu pad ∧ Terms.position (z32.map k)
    (Conjunction.target form) (Conjunction.begins form)

def AndReadings : Prop :=
  ∀ k extend pad form, conjunctionShape form pad k →
    simple k → run k 0 25 (width extend) →
    fits k (small pad) → fits k (large pad) → ∀ x, sampled x →
    (both x k pad ↔ x.Nodup) ∧ (both x k pad → x.length ≤ 8)

end Zodiac.Retention
