import Zodiac.Blind.Statements

namespace Zodiac.Blind

theorem invariant (fee : Penalty) {s t : List Char} (perm : s.Perm t) :
    (s.map fee).sum = (t.map fee).sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ p q => exact p.trans q

theorem compareRows (m : Rows) (fee : Penalty) (signs xs ys : List Char) (i : Nat)
    (covered : ∀ s ∈ ys, s ∈ signs) (size : xs.length = ys.length)
    (h : priced m fee signs i xs = true) :
    cost m i xs + (xs.map fee).sum ≤ cost m i ys + (ys.map fee).sum := by
  induction xs generalizing ys i with
  | nil => simp [cost]
  | cons x xs ih =>
    cases ys with
    | nil => simp at size
    | cons y ys =>
      simp only [priced,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
      have head := h.1 y (covered y (by simp))
      have tail := ih ys (i+1) (by intro c hc; exact covered c (by simp [hc])) (by simpa using size) h.2
      simp only [cost,List.map_cons,List.sum_cons]
      omega

theorem optimal : Optimal := by
  intro m fee signs order arg ok alternative other
  have q := compareRows m fee signs order alternative 0
    (fun _ h => other.mem_iff.mp h) (arg.trans other.symm).length_eq ok
  rw [invariant fee (arg.trans other.symm)] at q
  omega

end Zodiac.Blind
