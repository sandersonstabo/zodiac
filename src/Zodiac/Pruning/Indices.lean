import Zodiac.Pruning.Statements
import Zodiac.Turns.Path

namespace Zodiac.Pruning

open Rotation Turns

def cut (d : Char) (r : Word) := r.filter (· != d)

theorem stays {d : Char} {r : Word} (out : d ∉ r) : cut d r = r :=
  List.filter_eq_self.mpr fun _ mem => bne_iff_ne.mpr (fun h => out (h ▸ mem))

theorem shrink {d : Char} {r : Word} (nd : r.Nodup) (hd : d ∈ r) :
    (cut d r).length + 1 = r.length := by
  induction r with
  | nil => simp at hd
  | cons c t ih =>
    obtain ⟨gone,tail⟩ := List.nodup_cons.mp nd
    by_cases e : c = d
    · subst c
      have eq : cut d (d::t) = t := by
        simp only [cut,List.filter_cons,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
        exact stays gone
      rw [eq,List.length_cons]
    have ht := ih tail ((List.mem_cons.mp hd).resolve_left (Ne.symm e))
    simp [cut,e] at ht ⊢
    omega

theorem shift {d a : Char} {r : Word} (nd : r.Nodup) (hd : d ∈ r) (ha : a ∈ r) (ne : a ≠ d) :
    (cut d r).idxOf a + (if r.idxOf d < r.idxOf a then 1 else 0) = r.idxOf a := by
  induction r with
  | nil => simp at hd
  | cons c t ih =>
    obtain ⟨gone,tail⟩ := List.nodup_cons.mp nd
    by_cases eq : c = d
    · subst c
      have eq : cut d (d::t) = t := by
        simp only [cut,List.filter_cons,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
        exact stays gone
      rw [eq]
      simp [List.idxOf_cons,Ne.symm ne]
    by_cases same : c = a
    · subst c
      simp [cut,eq,List.idxOf_cons]
    have ht := ih tail ((List.mem_cons.mp hd).resolve_left (Ne.symm eq))
      ((List.mem_cons.mp ha).resolve_left (Ne.symm same))
    simp [cut,eq,same,List.idxOf_cons] at ht ⊢
    omega

theorem skip {d a b : Char} {r : Word} (nd : r.Nodup) (hd : d ∈ r)
    (ha : a ∈ r) (hb : b ∈ r) (ne : a ≠ d) (neq : b ≠ d) :
    jump (cut d r) a b ≤ jump r a b ∧ jump (cut d r) a b ≤ jump r a d + jump r d b := by
  have left := shift nd hd ha ne
  have right := shift nd hd hb neq
  have len := shrink nd hd
  have aa := List.idxOf_lt_length_of_mem ha
  have bb := List.idxOf_lt_length_of_mem hb
  have dd := List.idxOf_lt_length_of_mem hd
  have ad := separate ha ne
  have bd := separate hb neq
  unfold jump
  dsimp only
  split at left <;> split at right <;> (repeat' split) <;> omega

end Zodiac.Pruning
