import Zodiac.Diagonal.Panel

namespace Zodiac.Diagonal

open Intervals Profiles Counting

def inside (p : Cells) (j i : Nat) := decide (j ≤ p.idxOf i ∧ p.idxOf i < j+6)

def slices (p : Cells) :=
  ((List.range 33).flatMap fun j => chooseList (singletons.filter (inside p j)) 5).eraseDups

theorem bounds (v : Cells) (a b : Nat) : v.foldl min a ≤ a ∧ b ≤ v.foldl max b ∧
    ∀ j ∈ v, v.foldl min a ≤ j ∧ j ≤ v.foldl max b := by
  induction v generalizing a b with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨m,n,g⟩ := ih (min a x) (max b x)
    simp only [List.foldl_cons,List.forall_mem_cons]
    exact ⟨by omega,by omega,⟨by omega,by omega⟩,g⟩

theorem generate {s p : Cells} (h : eligible s) (small : width p s ≤ 6) : s ∈ slices p := by
  let v := s.map p.idxOf
  obtain ⟨lo,_,ok⟩ := bounds v 32 0
  change v.foldl max 0 + 1 - v.foldl min 32 ≤ 6 at small
  have restriction : s.filter (inside p (v.foldl min 32)) = s := by
    apply List.filter_eq_self.mpr
    intro i hi
    obtain ⟨x,y⟩ := ok (p.idxOf i) (List.mem_map.mpr ⟨i,hi,rfl⟩)
    exact decide_eq_true (by omega)
  rw [slices,List.mem_eraseDups,List.mem_flatMap]
  refine ⟨v.foldl min 32,List.mem_range.mpr (by omega),chosen.mpr ⟨?_,h.2⟩⟩
  have sub := h.1.filter (inside p (v.foldl min 32))
  rw [restriction] at sub
  exact sub

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem singles : Singles := by
  refine ⟨slices (nine 2),by decide +kernel,by decide +kernel,?_⟩
  have certificate : ∀ s ∈ slices (nine 2), width (nine 2) s ≤ 6 := by decide +kernel
  intro s
  constructor
  · intro h
    refine ⟨?_,certificate s h⟩
    rw [slices,List.mem_eraseDups,List.mem_flatMap] at h
    obtain ⟨_,_,t⟩ := h
    obtain ⟨sub,len⟩ := chosen.mp t
    exact ⟨sub.trans List.filter_sublist,len⟩
  exact fun e => generate e.1 e.2

end Zodiac.Diagonal
