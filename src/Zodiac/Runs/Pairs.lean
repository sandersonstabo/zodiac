import Zodiac.Runs.Statements

namespace Zodiac.Runs

open Rotation

def forbidden (a b : Char) :=
  a ≠ b ∧ (List.IsInfix [a,a] (retain [a,b] z13) ∨ List.IsInfix [a,a] (retain [a,b] z32))

instance (a b : Char) : Decidable (forbidden a b) := by
  unfold forbidden
  infer_instance

def cross (a b : Char) := match a with
  | '0' => False
  | 'A' => b ∈ "[AMEz".toList
  | 'N' => b ∈ "[Mz".toList
  | 'M' => b ∈ "[AM".toList
  | 'E' | 'z' => b ∉ "COM".toList
  | _ => True

instance (a b : Char) : Decidable (cross a b) := by
  unfold cross
  split <;> infer_instance

variable {α : Type} [DecidableEq α] {k : Key α}

theorem prevent (valid : Cycling k) {a b : Char} (seen : b ∈ z13 ++ z32)
    (fail : forbidden a b) : k a ≠ k b :=
  fun eq => fail.1 (exclude_other valid eq.symm seen fail.2).symm

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 1024

theorem crossTable : ∀ a ∈ z13.eraseDups, ∀ b ∈ z32.eraseDups,
    cross a b ∨ forbidden a b ∨ forbidden b a := by decide +kernel

theorem compatible (valid : Cycling k) (a b : Char) (ha : a ∈ z13) (hb : b ∈ z32)
    (eq : k a = k b) : cross a b := by
  rcases crossTable a (List.mem_eraseDups.mpr ha) b (List.mem_eraseDups.mpr hb) with h | h | h
  · exact h
  · exact (prevent valid (List.mem_append_right _ hb) h eq).elim
  · exact (prevent valid (List.mem_append_left _ ha) h eq.symm).elim

def loose := sites ++ [(0,26),(2,28),(9,6)]

theorem looseTable : ∀ i ∈ List.range 12, ∀ j ∈ List.range 31,
    cross (left i) (right j) → cross (left (i+1)) (right (j+1)) → (i,j) ∈ loose := by
  decide +kernel

theorem position {i j : Nat} (valid : Cycling k) (a : i < 13) (b : j < 32)
    (eq : link k i j) : cross (left i) (right j) := by
  apply compatible valid _ _ _ _ eq
  · have hi : i < z13.length := a
    rw [left,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  · have hj : j < z32.length := b
    rw [right,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
    exact List.getElem_mem hj

theorem tight (valid : Cycling k) {i j : Nat} (r : run k i j 2) : (i,j) ∈ sites := by
  obtain ⟨hi,hj,h⟩ := r
  have a : link k i j := h 0 (by decide)
  have b : link k (i+1) (j+1) := h 1 (by decide)
  have all := looseTable i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr (by omega))
    (position valid (by omega) (by omega) a) (position valid (by omega) (by omega) b)
  rcases List.mem_append.mp all with w|w
  · exact w
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at w
  rcases w with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change k 'A' = k 'E' at a
    change k 'E' = k 'L' at b
    exact (prevent valid (by decide +kernel : 'L' ∈ z13 ++ z32)
      (by decide +kernel : forbidden 'A' 'L') (a.trans b)).elim
  · change k 'N' = k 'z' at a
    change k 'z' = k 'P' at b
    exact (prevent valid (by decide +kernel : 'P' ∈ z13 ++ z32)
      (by decide +kernel : forbidden 'N' 'P') (a.trans b)).elim
  · change k '[' = k 'k' at a
    change k 'N' = k '[' at b
    exact (prevent valid (by decide +kernel : 'k' ∈ z13 ++ z32)
      (by decide +kernel : forbidden 'N' 'k') (b.trans a)).elim

theorem recorded (valid : Cycling k) (i j : Nat) : run k i j 2 ↔ (i,j) ∈ hits k := by
  rw [hits,List.mem_filter,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨tight valid h,h.2.2 0 (by decide),h.2.2 1 (by decide)⟩
  · rintro ⟨p,a,b⟩
    have bounds : ∀ s ∈ sites, s.1+2 ≤ 13 ∧ s.2+2 ≤ 32 := by decide +kernel
    obtain ⟨u,v⟩ := bounds (i,j) p
    refine ⟨u,v,?_⟩
    intro t lt
    rcases show t = 0 ∨ t = 1 by omega with rfl|rfl
    · exact a
    exact b

end Zodiac.Runs
