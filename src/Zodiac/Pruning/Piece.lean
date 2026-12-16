import Zodiac.Pruning.Indices

namespace Zodiac.Pruning

open Rotation Turns

theorem head (r s : Word) (a b : Char) (f : Nat → Nat) :
    penalty f r (a::b::s) = f (jump r a b) + penalty f r (b::s) := by
  simp only [penalty,gaps,List.map_cons,List.sum_cons]

theorem keep {a d : Char} (ne : a ≠ d) (s : Word) : cut d (a::s) = a::cut d s := by
  simp [cut,ne]

theorem discard (d : Char) (s : Word) : cut d (d::s) = cut d s := by
  simp [cut]

theorem piece {d : Char} {r : Word} (nd : r.Nodup) (hd : d ∈ r) (f : Nat → Nat)
    (law : contracts f) (s : Word) (sub : s ⊆ r) :
    penalty f (cut d r) (cut d s) ≤ penalty f r s := by
  match s with
  | [] => exact Nat.le_refl 0
  | [a] =>
    by_cases ne : a = d
    · subst a
      rw [discard]
      exact Nat.le_refl 0
    rw [keep ne]
    exact Nat.le_refl 0
  | a :: b :: t =>
    obtain ⟨ha,more⟩ := List.cons_subset.mp sub
    by_cases first : a = d
    · subst a
      rw [discard,head]
      exact Nat.le_add_left_of_le (piece nd hd f law (b::t) more)
    obtain ⟨hb,tail⟩ := List.cons_subset.mp more
    by_cases next : b = d
    · subst b
      match ht : t with
      | [] =>
        rw [keep first,discard]
        exact Nat.zero_le _
      | c :: u =>
        by_cases repeatD : c = d
        · subst c
          have shorter := piece nd hd f law (a::d::u) (List.cons_subset.mpr ⟨ha,tail⟩)
          rw [keep first,discard] at shorter
          rw [keep first,discard,discard]
          apply Nat.le_trans shorter
          rw [head,head r (d::u) a d,head r u d d]
          omega
        have hc := (List.cons_subset.mp tail).1
        have rest := piece nd hd f law (c::u) tail
        rw [keep repeatD] at rest
        rw [keep first,discard,keep repeatD,head,head r (c::u) a d,head r u d c,← Nat.add_assoc]
        have bridge := law.1 _ _ (skip nd hd ha hc first repeatD).2
        exact Nat.add_le_add (Nat.le_trans bridge (law.2 _ _)) rest
    have rest := piece nd hd f law (b::t) more
    rw [keep next] at rest
    rw [keep first,keep next,head,head r t a b]
    exact Nat.add_le_add (law.1 _ _ (skip nd hd ha hb first next).1) rest
termination_by s.length
decreasing_by all_goals simp_all only [List.length_cons] <;> omega

end Zodiac.Pruning
