import Zodiac.Counting.Model

namespace Zodiac.Counting

open Misprint Completion Rotation Alternation

variable {p : Placement} {g : Key Char} {x y l : Char}

instance (w : Word) (a b : Char) : Decidable (Conflict w a b) := by
  unfold Conflict
  infer_instance

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem doubleTable : ∀ p ∈ survivors,
    (∀ a ∈ doubles p, a ∈ printed p) ∧
    (∀ a ∈ printed p, a ∈ doubles p ↔ 2 ≤ (printed p).count a) ∧
    (∀ i ∈ long, clean p i = '0' ↔ i = 17+p.2) := by decide +kernel

theorem graphTable : ∀ p ∈ survivors, ∀ a ∈ doubles p, ∀ b ∈ printed p,
    (a,b) ∈ edges p ↔ Conflict (printed p) a b := by decide +kernel

theorem appears (ok : possible p) (d : x ∈ doubles p) : x ∈ printed p :=
  (doubleTable _ (survivor ok)).1 _ d

theorem doubleIff (ok : possible p) : x ∈ doubles p ↔ 2 ≤ (printed p).count x := by
  have table := (doubleTable _ (survivor ok)).2.1
  constructor
  · exact fun d => (table x (appears ok d)).mp d
  · intro two
    exact (table x (List.count_pos_iff.mp (by omega))).mpr two

theorem conflictDouble (ok : possible p) (h : Conflict (printed p) x y) : x ∈ doubles p := by
  have sub : List.Sublist [x,x] (printed p) :=
    h.2.2.sublist.trans List.filter_sublist
  apply (doubleIff ok).mpr
  simpa using sub.count_le x

theorem edgesIff (ok : possible p) :
    (∀ a ∈ doubles p, ∀ x ∈ printed p, (a,x) ∈ edges p → g a ≠ g x) ↔
    (∀ l, Follows (Stream p g l)) := by
  change _ ↔ ∀ l, Follows (project g l (printed p))
  rw [keyCriterion]
  constructor
  · intro valid a b bad
    have d := conflictDouble ok bad
    exact valid a d b bad.2.1 ((graphTable _ (survivor ok) a d b bad.2.1).mpr bad)
  · intro all a ha b hb e
    exact all a b ((graphTable _ (survivor ok) a ha b hb).mp e)

theorem nodupIff (ok : possible p) :
    (Stream p g l).Nodup ↔ ∀ a ∈ doubles p, g a ≠ l := by
  change (project g l (printed p)).Nodup ↔ _
  rw [List.nodup_iff_count]
  constructor
  · intro h a ha e
    have low := (doubleIff ok).mp ha
    have high := h a
    unfold project at high
    rw [List.count_filter (p := fun c => decide (g c = l)) (a := a) (decide_eq_true e)] at high
    omega
  · intro no a
    by_cases h : a ∈ project g l (printed p)
    · have same := of_decide_eq_true (List.mem_filter.mp h).2
      have ne : a ∉ doubles p := fun d => no _ d same
      rw [doubleIff ok] at ne
      unfold project
      rw [List.count_filter (p := fun c => decide (g c = l)) (a := a) (decide_eq_true same)]
      omega
    · rw [List.count_eq_zero.mpr h]
      decide

end Zodiac.Counting
