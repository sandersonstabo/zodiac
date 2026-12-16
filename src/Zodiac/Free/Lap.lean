import Zodiac.Turns.Path

namespace Zodiac.Free

open Turns Rotation

theorem next {r xs : Word} {a b : Char} {ys : Word}
    (nd : r.Nodup) (eq : r = xs ++ a :: b :: ys) : jump r a b = 0 := by
  subst r
  have dis := (List.nodup_append.mp nd).2.2
  have fa : a ∉ xs := fun h => dis a h a (by simp) rfl
  have fb : b ∉ xs := fun h => dis b h b (by simp) rfl
  have ne : a ≠ b := fun h => (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 (by simp [h])
  simp [jump,List.idxOf_append,List.idxOf_cons,fa,fb,ne]

theorem edge {r xs : Word} {a b : Char} {ys : Word}
    (nd : r.Nodup) (eq : r = xs ++ [a]) (head : r = b :: ys) : jump r a b = 0 := by
  have start : r.idxOf b = 0 := by simp [head]
  subst r
  have fa : a ∉ xs := fun h => (List.nodup_append.mp nd).2.2 a h a (by simp) rfl
  unfold jump
  dsimp only
  rw [start,List.idxOf_append,ite_eq_right fa]
  simp

theorem pass (r : Word) (nd : r.Nodup) (ys : Word) (xs : Word) (eq : r = xs ++ ys) :
    (gaps r ys).sum = 0 := by
  induction ys generalizing xs with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil => rfl
    | cons b rest =>
      have t := ih (xs ++ [a]) (by simpa using eq)
      rw [gaps,List.sum_cons,next nd eq,t]

theorem lap (r : Word) (nd : r.Nodup) (ys : Word) (xs : Word) (eq : r = xs ++ ys) :
    (gaps r (ys ++ r)).sum = 0 := by
  induction ys generalizing xs with
  | nil => exact pass r nd r [] rfl
  | cons a tail ih =>
    have t := ih (xs ++ [a]) (by simpa using eq)
    cases tail with
    | nil =>
      cases head : r with
      | nil => simp [head] at eq
      | cons b rest =>
        have s := edge nd eq head
        simp only [List.nil_append] at t
        rw [head] at s t
        rw [List.cons_append,List.nil_append,gaps,List.sum_cons,s,t]
    | cons b rest =>
      rw [List.cons_append,List.cons_append,gaps,List.sum_cons,next nd eq]
      rw [List.cons_append] at t
      rw [t]

theorem partialLap {r xs ys : Word} (nd : r.Nodup) (h : r ++ r = xs ++ ys) :
    (gaps r xs).sum = 0 := by
  have v := monotone r xs ys
  rw [←h,lap r nd r [] rfl] at v
  omega

end Zodiac.Free
