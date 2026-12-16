import Zodiac.Overlap.Erase

namespace Zodiac.Overlap

open Rotation

set_option maxRecDepth 24576
set_option maxHeartbeats 72000000

variable {α : Type} [DecidableEq α] {k f : Key α} {x y z : Word} {a : α} {b c : Char}

omit [DecidableEq α] in
theorem kept (y : Word) (k f : Key α) : preserves y k (extend y k f) := by
  intro s m
  simp [extend,m]

theorem established (h : spare x y k f) (m : c ∈ y) :
    project (extend y k f) (k c) x = project k (k c) (retain y x) := by
  rw [project,project,retain,List.filter_filter]
  apply List.filter_congr
  intro s e
  by_cases p : s ∈ y
  · simp [extend,p]
  simp [extend,p,h.1 s e p c m]

theorem isolated (u : ∀ c ∈ y, k c ≠ a) (r : b ∈ project (extend y k f) a x) :
    b ∈ x ∧ b ∉ y ∧ f b = a := by
  obtain ⟨s,m⟩ := List.mem_filter.mp r
  have q : extend y k f b = a := of_decide_eq_true m
  by_cases e : b ∈ y
  · exact False.elim (u b e (by simpa [extend,e] using q))
  exact ⟨s,e,by simpa [extend,e] using q⟩

theorem alone (s : ∀ b ∈ z, ∀ c ∈ z, b = c) : Common z [] := by
  cases z with
  | nil => exact ⟨[],.nil,⟨0,List.nil_infix⟩,⟨0,List.nil_infix⟩⟩
  | cons c z =>
    refine ⟨[c],by simp,⟨(c::z).length,?_⟩,⟨0,List.nil_infix⟩⟩
    have l : c::z = List.replicate (c::z).length c :=
      List.eq_replicate_iff.mpr ⟨rfl,fun b r => s b r c (by simp)⟩
    rw [copies,List.flatten_replicate_singleton,← l]
    exact List.infix_refl _

theorem sufficient (h : spare x y k f) (g : joint (retain y x) y k) : joint x y (extend y k f) := by
  intro a
  rw [← transfer (kept y k f) a (List.Subset.refl y)]
  by_cases old : ∃ c ∈ y, k c = a
  · obtain ⟨c,m,rfl⟩ := old
    rw [established h m]
    exact g _
  have u : ∀ c ∈ y, k c ≠ a := by simpa using old
  have v : project k a y = [] := List.filter_eq_nil_iff.mpr fun c m => by simp [u c m]
  rw [v]
  apply alone
  intro b i c j
  obtain ⟨e,r,t⟩ := isolated (f:=f) u i
  obtain ⟨l,p,q⟩ := isolated (f:=f) u j
  exact h.2 b e r c l p (t.trans q.symm)

end Zodiac.Overlap
