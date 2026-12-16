import Zodiac.Conjunction.Stages

namespace Zodiac.Conjunction

open Rotation Runs Counting Window Inverse Terms
open Projection (finalSign extras)
open Alternatives (partialKey visible contains records kept)

set_option maxRecDepth 8192
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char}

open Projection (selections respects)

variable {ps : List Word}

theorem subsetOf (h : respects ps v) (g : ∀ t ∈ ps, t ⊆ w) : v ⊆ w := by
  induction ps generalizing v with
  | nil =>
    change v = [] at h
    simp [h]
  | cons t ps ih =>
    cases v
    · exact False.elim h
    exact List.cons_subset.mpr ⟨g _ (.head _) h.1,ih h.2 fun x hx => g x (.tail _ hx)⟩

theorem within (pad extend : Bool) :
    ∀ f ∈ menu pad, ∀ t ∈ sets pad extend f, t ⊆ common pad f := by
  cases pad <;> cases extend <;> decide +kernel

theorem markers (nd : (signs.map k).Nodup)
    (h : respects (sets pad extend form) ((sequence form).map k)) : fixedLetters form k := by
  have distinct := simpleOf nd
  have d (a b : Char) (na : a ∈ z13) (nb : b ∈ z13) (ne : a ≠ b) : k a ≠ k b :=
    fun e => ne (distinct _ na _ nb e)
  have ma := d 'M' 'A' (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ba := d '[' 'A' (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have bm := d '[' 'M' (by decide +kernel) (by decide +kernel) (by decide +kernel)
  cases form <;> simp only [arrangedNone,arrangedSome,sets,respects] at h
  · have a : k 'A' = 'O' := List.mem_singleton.mp h.1
    have b : k 'M' ∈ ['O','N'] := h.2.1
    rw [a] at ma
    exact ⟨a,List.mem_singleton.mp ((List.mem_cons.mp b).resolve_left ma)⟩
  have a : k 'A' = 'O' := List.mem_singleton.mp h.1
  have b : k 'M' ∈ ['O','R'] := h.2.1
  rw [a] at ma ba
  have r := List.mem_singleton.mp ((List.mem_cons.mp b).resolve_left ma)
  rw [r] at bm
  have w : k '[' ∈ ['O','R','W'] := h.2.2.1
  exact ⟨a,r,List.mem_singleton.mp ((List.mem_cons.mp ((List.mem_cons.mp w).resolve_left ba)).resolve_left bm)⟩

theorem firstRange (m : form ∈ menu pad)
    (h : respects (sets pad extend form) ((sequence form).map k)) :
    (signs.map k).take (leadingCount extend) ⊆ big form := by
  have o : 'O' ∈ big form := (lists pad form m).2.1 (lists pad form m).2.2.1
  cases form <;> cases extend <;>
    simp only [mapped,arrangedNone,arrangedSome,sets,respects,leadingCount,
      List.take_succ_cons,List.take_zero,List.cons_subset,List.nil_subset,and_true,
      Bool.false_eq_true,ite_true,ite_false] at h ⊢ <;>
    have a : k 'A' = 'O' := List.mem_singleton.mp h.1 <;> rw [a]
  · exact ⟨o,h.2.2.1,h.2.2.2.1⟩
  · exact ⟨o,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
  · exact ⟨o,h.2.2.2.1,h.2.2.2.2.1⟩
  exact ⟨o,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩

theorem completeMenu (m : form ∈ menu pad)
    (h : selections [] (sets pad extend form) ((sequence form).map k)) :
    matchesKey pad extend form k := by
  have nd := ((arranged form).map k).nodup_iff.mp h.1
  have subset := subsetOf h.2 (within pad extend _ m)
  have lock := markers nd h.2
  refine ⟨⟨by rw [List.length_map];rfl,nd,List.Subset.trans ((arranged form).map k).symm.subset subset,?_⟩,lock⟩
  intro c hc
  have high := firstRange m h.2 hc
  cases form with
  | none => exact high
  | some a =>
    refine ((lists pad _ m).2.2.2 _ high).resolve_right ?_
    rw [← lock.2.2]
    rw [← List.map_take] at hc
    obtain ⟨s,p,rfl⟩ := List.mem_map.mp hc
    have g : ∀ b ∈ signs.take (leadingCount extend), b ∈ z13 ∧ b ≠ '[' := by
      cases extend <;> decide +kernel
    exact fun eq => (g _ p).2 (simpleOf nd _ (g _ p).1 _ (by decide +kernel) eq)

end Zodiac.Conjunction
