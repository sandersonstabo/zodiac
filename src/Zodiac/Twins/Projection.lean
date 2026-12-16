import Zodiac.Twins.Statements

namespace Zodiac.Twins

open Rotation Overlap Copied

set_option maxRecDepth 32768
set_option maxHeartbeats 86000000
set_option synthInstance.maxSize 2048

variable {α : Type} [DecidableEq α] {k : Key α} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

theorem characterization : Characterization := by
  intro α _ k u v w c absent
  constructor
  · intro s
    have eq := s (k c)
    have h : project k (k c) v ++ [c] = [c] ++ project k (k c) v := by
      apply List.append_cancel_right (bs:=project k (k c) w)
      apply List.append_cancel_left (as:=project k (k c) u)
      simpa [project,List.append_assoc] using eq
    cases e : project k (k c) v with
    | nil => rfl
    | cons a l =>
      rw [e] at h
      have g : a = c := (List.cons.inj h).1
      have t : c ∈ project k (k c) v := by rw [e,g]; simp
      exact False.elim (absent (List.mem_filter.mp t).1)
  intro e a
  by_cases h : k c = a
  · subst a
    unfold project at e
    simp [project,e]
  simp [project,h]

theorem invariance : Invariance := by
  intro α _ k x y z e
  unfold joint
  unfold same at e
  simp only [e]

theorem left : (block u v w c).eraseIdx u.length = u ++ v ++ c::w := by
  simp [block,List.eraseIdx_append]

theorem right : (block u v w c).eraseIdx (u.length+1+v.length) = u ++ c::(v++w) := by
  unfold block
  rw [List.eraseIdx_append,ite_eq_right (by omega),
    show u.length + 1 + v.length - u.length = v.length + 1 by omega,
    List.eraseIdx_cons_succ,List.eraseIdx_append]
  simp

end Zodiac.Twins
