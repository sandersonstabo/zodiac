import Zodiac.Overlap.Statements
import Zodiac.Rotation.Walk

namespace Zodiac.Overlap

open Rotation

set_option maxRecDepth 24576
set_option maxHeartbeats 72000000

variable {α : Type} [DecidableEq α] {k f : Key α} {x y z : Word} {a : α} {b c : Char}

theorem commute (x y : Word) (k : Key α) (a : α) :
    project k a (retain y x) = retain y (project k a x) := by
  unfold retain project
  rw [List.filter_filter,List.filter_filter]
  exact List.filter_congr fun _ _ => Bool.and_comm _ _

theorem constraint : Constraint := by
  intro α inst k x y h a
  have r : retain y (project k a y) = project k a y := by
    rw [← commute]
    have z : retain y y = y := List.filter_eq_self.mpr (by simp)
    rw [z]
  rw [commute]
  have p := filter_common (fun c => y.contains c) (h a)
  change Common (retain y (project k a x)) (retain y (project k a y)) at p
  rwa [r] at p

theorem shared (m : c ∈ retain y x) : c ∈ x ∧ c ∈ y := by simpa [retain] using m

theorem transfer (h : preserves y k f) (a : α) (s : z ⊆ y) : project k a z = project f a z :=
  List.filter_congr fun c m => by simp [h c (s m)]

theorem necessary (h : preserves y k f) (t : joint x y f) : joint (retain y x) y k := by
  intro a
  rw [transfer h _ (show retain y x ⊆ y from fun _ v => (shared v).2),transfer h _ (List.Subset.refl y)]
  exact constraint _ _ _ t a

omit [DecidableEq α] in
theorem required (h : preserves y k f) (t : unique x f) : unique (retain y x) k := by
  intro c u d v eq
  rw [h _ (shared u).2,h _ (shared v).2] at eq
  exact t _ (shared u).1 _ (shared v).1 eq

end Zodiac.Overlap
