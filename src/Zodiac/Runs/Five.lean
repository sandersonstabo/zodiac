import Zodiac.Runs.Cut

namespace Zodiac.Runs

open Rotation

variable {α : Type} [DecidableEq α] {k : Key α} {a : α} {t : Nat} {short : Bool}

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 2048

def permitted (u v : Char) : Prop :=
  (u = '0' → v = 'M') ∧ (v ≠ 'M' → ¬ forbidden u v ∧ ¬ forbidden v u)

instance (u v : Char) : Decidable (permitted u v) := by unfold permitted; infer_instance

theorem away (h : reset k a short t) (same : a = k '0') {b : Char} (seen : b ∈ z32)
    (other : b ≠ 'M') : k b ≠ a := by
  intro bad
  exact other (onlyGap h seen (same.symm.trans bad.symm)).2.2.1

theorem pairRule (h : reset k a short t) (exc : a = k '0') {u v : Char}
    (x : u ∈ z13) (y : v ∈ z32) (eq : k u = k v) : permitted u v := by
  constructor
  · rintro rfl
    exact (onlyGap h y eq).2.2.1
  intro other
  have ne := away h exc y other
  have nx : k u ≠ a := fun p => ne (eq.symm.trans p)
  exact ⟨fun fail => ban h.1 nx (List.mem_append_right _ y) fail eq,
    fun fail => ban h.1 ne (List.mem_append_left _ x) fail eq.symm⟩

theorem inShort {i : Nat} (ok : i < 13) : left i ∈ z13 := by
  have all : ∀ t ∈ List.range 13, left t ∈ z13 := by decide +kernel
  exact all _ (List.mem_range.mpr ok)

theorem inLong {j : Nat} (ok : j < 32) : right j ∈ z32 := by
  have all : ∀ t ∈ List.range 32, right t ∈ z32 := by decide +kernel
  exact all _ (List.mem_range.mpr ok)

theorem pattern (h : reset k a short t) (exc : a = k '0') (r : run k 1 6 5) :
    fivePattern k := by
  have e : k 'E' = k 'k' := r.2.2 0 (by decide)
  have n : k 'N' = k '[' := r.2.2 1 (by decide)
  have z : k 'z' = k 'A' := r.2.2 2 (by decide)
  have d : k '0' = k 'M' := r.2.2 3 (by decide)
  have f : k 'K' = k 'f' := r.2.2 4 (by decide)
  have ax : k 'A' ≠ a := away h exc (by decide +kernel) (by decide)
  have ex : k 'E' ≠ a := away h exc (by decide +kernel) (by decide)
  have nx : k 'N' ≠ a := by rw [n]; exact away h exc (by decide +kernel) (by decide)
  have fx : k 'f' ≠ a := away h exc (by decide +kernel) (by decide)
  have ak : k 'A' ≠ k 'k' := ban h.1 ax (by decide +kernel) (by decide +kernel)
  have af : k 'A' ≠ k 'f' := ban h.1 ax (by decide +kernel) (by decide +kernel)
  have na : k 'N' ≠ k 'A' := ban h.1 nx (by decide +kernel) (by decide +kernel)
  have ne : k 'N' ≠ k 'E' := ban h.1 nx (by decide +kernel) (by decide +kernel)
  have nf : k 'N' ≠ k 'f' := ban h.1 nx (by decide +kernel) (by decide +kernel)
  unfold fivePattern
  refine ⟨?_,?_⟩
  · change [k 'A',k 'E',k 'N',k 'z',k '0',k 'K',k '0',k 'M',k '0',k '[',k 'N',k 'A',k 'M'] = _
    rw [z,← d,← n]
  grind

theorem five (h : reset k a short t) {i j : Nat} (r : run k i j 5) :
    i = 1 ∧ j = 6 ∧ a = k '0' ∧ short = true ∧ (t = 5 ∨ t = 6) ∧ fivePattern k := by
  obtain ⟨hi,hj,seq⟩ := r
  have circle : ∀ u ∈ List.range 9, ∃ d ∈ List.range 5, left (u+d) = '0' := by decide +kernel
  obtain ⟨d,mem,x⟩ := circle i (List.mem_range.mpr (by omega))
  have m := List.mem_range.mp mem
  have eq := seq d m
  unfold link at eq
  rw [x] at eq
  obtain ⟨exc,side,_,cut⟩ := onlyGap h (inLong (by omega)) eq
  have table : ∀ u ∈ List.range 9, ∀ v ∈ List.range 28,
      (∀ e ∈ List.range 5, permitted (left (u+e)) (right (v+e))) → u = 1 ∧ v = 6 := by
    decide +kernel
  obtain ⟨rfl,rfl⟩ := table i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr (by omega)) (by
    intro e mem
    have lt := List.mem_range.mp mem
    exact pairRule h exc (inShort (by omega)) (inLong (by omega)) (seq e lt))
  exact ⟨rfl,rfl,exc,side,cut,pattern h exc ⟨hi,hj,seq⟩⟩

theorem oneBreak : OneBreak := by
  intro α inst k a short t h
  refine ⟨fun _ _ => five h,?_⟩
  intro i j n r
  by_cases le : 6 ≤ n
  · have u := (five h (part r 0 5 (by omega))).1
    have v := (five h (part r 1 5 (by omega))).1
    omega
  omega

end Zodiac.Runs
