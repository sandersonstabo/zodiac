import Zodiac.Conjunction.Order

namespace Zodiac.Conjunction

open Rotation Runs Counting Window Inverse Terms
open Projection (finalSign extras)
open Alternatives (partialKey visible contains records kept)

set_option maxRecDepth 8192
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char}

open Projection (respects selections)

theorem lists (pad : Bool) :
    ∀ t ∈ menu pad, big t ⊆ common pad t ∧ doubles t ⊆ big t ∧ 'O' ∈ doubles t ∧
      (∀ c ∈ big t, c ∈ doubles t ∨ c = 'W') := by
  cases pad <;> decide +kernel

theorem mapped (k : Key Char) :
    signs.map k = [k 'A',k 'N',k '0',k 'K',k 'E',k 'z',k 'M',k '['] := rfl

theorem arrangedNone (k : Key Char) :
    (sequence none).map k = [k 'A',k 'M',k 'N',k '0',k 'K',k 'E',k 'z',k '['] := rfl

theorem arrangedSome (k : Key Char) (a : Char) :
    (sequence (some a)).map k = [k 'A',k 'M',k '[',k 'N',k '0',k 'K',k 'E',k 'z'] := rfl

theorem constrained (h : matchesKey pad extend form k) (m : form ∈ menu pad) :
    selections [] (sets pad extend form) ((sequence form).map k) := by
  obtain ⟨_,highIn,_,_⟩ := lists pad _ m
  have all := h.1.2.2.1
  have high := List.Subset.trans h.1.2.2.2 highIn
  have lock := h.2
  refine ⟨((arranged form).map k).nodup_iff.mpr h.1.2.1,?_⟩
  cases extend <;> cases form <;>
    simp only [mapped,arrangedNone,arrangedSome,sets,respects,leadingCount,fixedLetters,
      List.take_succ_cons,List.take_zero,List.cons_subset,List.nil_subset,and_true,
      Bool.false_eq_true,ite_true,ite_false] at all high lock ⊢ <;>
    have one : 'O' ∈ "O".toList := by decide +kernel
  · exact ⟨lock.1.symm ▸ one,lock.2.symm ▸ (by decide +kernel : 'N' ∈ "ON".toList),
      high.2.1,high.2.2,all.2.2.2.1,all.2.2.2.2.1,all.2.2.2.2.2.1,all.2.2.2.2.2.2.2⟩
  · exact ⟨lock.1.symm ▸ one,lock.2.1.symm ▸ (by decide +kernel : 'R' ∈ "OR".toList),
      lock.2.2.symm ▸ (by decide +kernel : 'W' ∈ "ORW".toList),high.2.1,high.2.2,all.2.2.2.1,
      all.2.2.2.2.1,all.2.2.2.2.2.1⟩
  · exact ⟨lock.1.symm ▸ one,lock.2.symm ▸ (by decide +kernel : 'N' ∈ "ON".toList),
      high.2.1,high.2.2.1,high.2.2.2,all.2.2.2.2.1,all.2.2.2.2.2.1,all.2.2.2.2.2.2.2⟩
  · exact ⟨lock.1.symm ▸ one,lock.2.1.symm ▸ (by decide +kernel : 'R' ∈ "OR".toList),
      lock.2.2.symm ▸ (by decide +kernel : 'W' ∈ "ORW".toList),high.2.1,high.2.2.1,high.2.2.2,
      all.2.2.2.2.1,all.2.2.2.2.2.1⟩

end Zodiac.Conjunction
