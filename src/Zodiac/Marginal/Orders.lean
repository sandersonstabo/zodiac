import Zodiac.Marginal.Ordering

namespace Zodiac.Marginal.Ordering

open Rotation Counting

theorem sites : Sites := by
  unfold Sites
  decide +kernel

theorem listed (n : Nat) (xs : Word) (nd : xs.Nodup) (s : Word) :
    s ∈ arrangements n xs ↔ selection xs n s := by
  induction n generalizing xs s with
  | zero =>
    cases s <;> simp [arrangements,selection]
  | succ n ih =>
    rw [arrangements,List.mem_flatMap]
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
      obtain ⟨sub,hs,len⟩ := (ih _ (nd.erase x) w).mp hw
      refine ⟨List.cons_subset.mpr ⟨hx,sub.trans List.erase_subset⟩,
        List.nodup_cons.mpr ⟨fun h => nd.not_mem_erase (sub h),hs⟩,?_⟩
      simp [len]
    · rintro ⟨sub,hs,len⟩
      cases s with
      | nil => contradiction
      | cons a w =>
        obtain ⟨ha,hw⟩ := List.cons_subset.mp sub
        obtain ⟨no,ok⟩ := List.nodup_cons.mp hs
        refine ⟨a,ha,List.mem_map.mpr ⟨w,(ih _ (nd.erase a) w).mpr ?_,rfl⟩⟩
        refine ⟨?_,ok,Nat.succ.inj len⟩
        intro x hx
        exact nd.mem_erase_iff.mpr ⟨by rintro rfl; contradiction,hw hx⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem remaining : (arrangements 5 labels).filter retained = four := by
  unfold retained
  rw [sites.2.1,sites.2.2.1]
  decide +kernel

theorem census : Census := by
  have nd : labels.Nodup := by decide +kernel
  have iff (s) : s ∈ four ↔ selection labels 5 s ∧ retained s := by
    rw [← remaining,List.mem_filter,listed 5 labels nd]
  exact ⟨selectionCount labels labels nd nd,
    ⟨four,by decide +kernel,rfl,iff⟩,fun s => (iff s).symm⟩

theorem rearrangement : Rearrangement := by
  intro α xs ys eq f
  unfold sumBy
  induction eq with
  | nil => exact ⟨rfl,rfl⟩
  | cons a _ h => simp only [List.map_cons,List.sum_cons,List.prod_cons,h.1,h.2,and_self]
  | swap a b t =>
    simp only [List.map_cons,List.sum_cons,List.prod_cons]
    exact ⟨Nat.add_left_comm _ _ _,Nat.mul_left_comm _ _ _⟩
  | trans _ _ a b => exact ⟨a.1.trans b.1,a.2.trans b.2⟩

theorem scaled {α : Type} (xs : List α) (n : Nat) (f : α → Nat) :
    sumBy xs (fun a => n * f a) = n * sumBy xs f := by
  induction xs with
  | nil => simp [sumBy]
  | cons a xs h =>
    simp only [sumBy,List.map_cons,List.sum_cons,Nat.mul_add] at *
    rw [h]

theorem weights : Weights := by
  intro α xs f g h
  rw [scaled,scaled]
  have bound : sumBy xs g ≤ sumBy xs f ∧ (∀ a ∈ xs, sumBy xs f = 0 → g a = 0) := by
    induction xs with
    | nil => simp [sumBy]
    | cons a xs ih =>
      have top := h a (.head _)
      obtain ⟨ineq,miss⟩ := ih (fun x hx => h x (.tail _ hx))
      refine ⟨Nat.add_le_add top ineq,?_⟩
      intro b mem z
      change f a + sumBy xs f = 0 at z
      rcases List.mem_cons.mp mem with rfl|hb
      · omega
      · exact miss b hb (by omega)
  exact ⟨Nat.mul_le_mul_left _ bound.1,rfl,bound.2⟩

end Zodiac.Marginal.Ordering
