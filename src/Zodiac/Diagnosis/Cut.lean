import Zodiac.Diagnosis.Statements

namespace Zodiac.Diagnosis

open Rotation Controls Overlap

set_option maxRecDepth 32768
set_option maxHeartbeats 108000000
set_option synthInstance.maxSize 2048

variable {α : Type} [DecidableEq α] {k : Key α} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

theorem remove (k : Key α) (a : α) (y : Word) (i : Nat) :
    project k a (y.eraseIdx i) = project k a (y.take i) ++ project k a (y.drop (i+1)) := by
  simp only [List.eraseIdx_eq_take_drop_succ,project,List.filter_append]

theorem others (k : Key α) (a : α) (h : i < y.length) (u : a ≠ k y[i]) :
    project k a (y.eraseIdx i) = project k a y := by
  have t := List.take_append_drop (i+1) y
  rw [List.take_succ_eq_append_getElem h] at t
  have m := congrArg (project k a) t
  rw [remove]
  simpa only [project,List.filter_append,List.filter_cons,decide_eq_true_eq,ite_eq_right u.symm,
    List.filter_nil,List.append_nil] using m

theorem cut : Cut := by
  intro α _ k x y i h
  constructor
  · intro g
    constructor
    · intro a p
      rw [← others k a h p]
      exact g a
    rw [← remove]
    exact g _
  rintro ⟨m,n⟩ a
  by_cases p : a = k y[i]
  · rw [p,remove]
    exact n
  rw [others k a h p]
  exact m _ p

end Zodiac.Diagnosis
