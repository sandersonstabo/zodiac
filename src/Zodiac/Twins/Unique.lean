import Zodiac.Twins.Projection

namespace Zodiac.Twins

open Rotation Overlap Copied

set_option maxRecDepth 32768
set_option maxHeartbeats 86000000
set_option synthInstance.maxSize 2048

variable {α : Type} [DecidableEq α] {k : Key α} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

theorem adjacent (e : project k (k c) v = []) :
    List.IsInfix [c,c] (project k (k c) (block u v w c)) := by
  refine ⟨project k (k c) u,project k (k c) w,?_⟩
  unfold project at e
  simp [block,project,e]

theorem survives (e : project k (k c) v = []) (p : i ≠ u.length)
    (q : i ≠ u.length + 1 + v.length) :
    List.IsInfix [c,c] (project k (k c) ((block u v w c).eraseIdx i)) := by
  unfold block
  rw [List.eraseIdx_append]
  split
  · exact adjacent (u:=u.eraseIdx i) (w:=w) e
  let j := i - (u.length+1)
  rw [show i-u.length = j+1 from by unfold j; omega,List.eraseIdx_cons_succ,List.eraseIdx_append]
  split
  · have t : project k (k c) (v.eraseIdx j) = [] := by
      rw [project,List.filter_eq_nil_iff] at e ⊢
      exact fun b h => e b (List.eraseIdx_subset h)
    exact adjacent (u:=u) (w:=w) t
  rw [show j-v.length = j-(v.length+1)+1 from by unfold j at *; omega,List.eraseIdx_cons_succ]
  exact adjacent (u:=u) (w:=w.eraseIdx (j-(v.length+1))) e

theorem uniquePair : UniquePair := by
  intro α _ k x u v w c d m ne letter e g
  have no {y : Word} (f : List.IsInfix [c,c] (project k (k c) y)) : ¬ joint x y k := by
    intro h
    exact ne (doubled (h _) (.inr f) (.inl (by simp [project,m,letter])))
  refine ⟨no (adjacent e),?_⟩
  intro i
  constructor
  · intro t
    exact Classical.byContradiction fun h =>
      no (survives e (not_or.mp h).1 (not_or.mp h).2) t
  have absent : c ∉ v := by
    intro h
    have q : c ∈ project k (k c) v := by simp [project,h]
    simp [e] at q
  rintro (rfl|rfl)
  · rw [left]
    exact g
  rw [right]
  exact (invariance _ _ _ _ ((characterization k u v w c absent).mpr e)).mp g

end Zodiac.Twins
