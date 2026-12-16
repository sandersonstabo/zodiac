import Zodiac.Conjunction.Limits

namespace Zodiac.Conjunction

open Rotation Runs Counting Window Inverse Terms
open Projection (finalSign extras)
open Alternatives (partialKey visible contains records kept)

set_option maxRecDepth 8192
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char}

def high := "EILORST".toList
def reserve := "BEFILPSTU".toList

def anchor : Option Char → Char
  | none => 'C'
  | some a => a

def center : Option Char → Char
  | none => 'E'
  | some _ => 'T'

def afterM (f : Option Char) := (target f).drop (10 - begins f)

def rest (f : Option Char) :=
  "OOEE".toList ++ [anchor f,center f] ++ (afterM f).take 3 ++ (afterM f).drop 4

def capacity (pad : Bool) (f : Option Char) (a : Char) :=
  (if a ∈ common pad f then 1 else 0) + (if a ∈ high then 1 else 0)

theorem enough (pad : Bool) :
    ∀ t ∈ menu pad, reserve ⊆ common pad t ∧ common pad t ⊆ Partial.alphabet ∧
      rest t ⊆ Partial.alphabet ∧ ∀ a ∈ Partial.alphabet,
        capacity pad t a + (rest t).count a ≤ sharedSize pad a := by
  cases pad <;> decide +kernel

theorem spare (len : v.length = 8) : ∃ b ∈ reserve, b ∉ v := by
  apply Classical.byContradiction
  intro bad
  have sub : reserve ⊆ v := by
    intro c hc
    exact Classical.byContradiction fun no => bad ⟨c,hc,no⟩
  have low : 9 ≤ v.length := (by decide +kernel : reserve.Nodup).length_le_of_subset sub
  omega

theorem withoutMiddle (h : matchesKey pad extend form k) :
    (signs.map k).take (leadingCount extend) ⊆ high := by
  intro c hc
  have g := h.1.2.2.2 hc
  cases form with
  | some a => exact g
  | none =>
    have valid := Window.simpleOf h.1.2.1
    have ne : c ≠ 'N' := by
      rw [← h.2.2]
      rw [← List.map_take] at hc
      obtain ⟨s,p,rfl⟩ := List.mem_map.mp hc
      have f : ∀ a ∈ signs.take (leadingCount extend), a ∈ z13 ∧ a ≠ 'M' := by
        cases extend <;> decide +kernel
      exact fun eq => (f _ p).2 (valid _ (f _ p).1 _ (by decide +kernel) eq)
    exact (show ∀ a ∈ doubles none, a ≠ 'N' → a ∈ high by decide +kernel) _ g ne

end Zodiac.Conjunction
