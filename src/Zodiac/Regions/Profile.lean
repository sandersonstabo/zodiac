import Zodiac.Regions.Labels

namespace Zodiac.Regions

open Boxes

variable {α β γ : Type}

theorem unique : Unique := by
  intro α β label a rows table x
  induction table with
  | @done a b h =>
    cases ha : fits x a
    · simp [visible,ha]
    simp [visible,ha,h x ha]
  | skip h => simp [visible,h x]
  | @branch a p u v _ _ left right =>
    have split : visible x (u ++ v) = visible x u ++ visible x v := by simp [visible]
    rw [split,left,right,cons,cons]
    cases p x <;> cases fits x a <;> rfl

theorem change {label : α → β} {a : Cell α} {rows : List (Row α β)}
    (f : β → γ) (h : Divide label a rows) :
    Divide (f ∘ label) a (rows.map fun r => (r.1,f r.2)) := by
  induction h with
  | done h => exact Divide.done fun x hx => congrArg f (h x hx)
  | skip h => exact Divide.skip h
  | branch _ _ left right =>
    rw [List.map_append]
    exact Divide.branch left right

theorem distinguish : Distinguish := by
  intro α tests a
  induction tests generalizing a with
  | nil => exact ⟨_,Divide.done (b := []) fun _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨u,yes⟩ := ih (p::a)
    obtain ⟨v,no⟩ := ih ((fun x => !p x)::a)
    have extendLabel {q : Test α} {r} (k : Divide (signature ps) (q::a) r) (b : Bool)
        (eq : ∀ x, q x = true → p x = b) :
        ∃ t, Divide (signature (p::ps)) (q::a) t := by
      have larger := change (List.cons b) k
      suffices ∀ {s rows}, Divide (List.cons b ∘ signature ps) s rows →
          (∀ x, fits x s → p x = b) → Divide (signature (p::ps)) s rows by
        exact ⟨_,this larger fun x hx => eq x (by rw [cons] at hx; exact (Bool.and_eq_true_iff.mp hx).1)⟩
      intro s rows tree
      induction tree with
      | done h =>
        intro forced
        apply Divide.done
        intro x hx
        rw [← h x hx]
        simp [signature,forced x hx]
      | skip h => exact fun _ => Divide.skip h
      | branch _ _ left right =>
        intro forced
        refine Divide.branch (left ?_) (right ?_) <;> intro x hx <;> apply forced <;>
          rw [cons] at hx <;> exact (Bool.and_eq_true_iff.mp hx).2
    obtain ⟨_,l⟩ := extendLabel yes true fun _ h => h
    obtain ⟨_,r⟩ := extendLabel no false fun _ h => by simpa using h
    exact ⟨_,Divide.branch l r⟩

theorem tagged : Tagged := by
  intro α β space w label a rows tree criterion
  induction tree with
  | @done a b h =>
    have eq : (fun x => fits x a && criterion (label x)) = fun x => fits x a && criterion b := by
      funext x
      cases e : fits x a
      · rfl
      rw [h x e]
    simp [eq]
  | @skip a h =>
    have no : (fun x => fits x a && criterion (label x)) = fun _ => false := by
      funext x
      simp [h x]
    have empty : space.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
    simp [no,Boxes.mass,empty]
  | @branch a p u v _ _ left right =>
    rw [List.map_append,List.sum_append,← left,← right,← splitMass]
    · congr 1
      funext x
      simp only [cons]
      cases p x <;> cases fits x a <;> cases criterion (label x) <;> rfl
    intro x _
    simp only [cons]
    cases p x <;> simp

end Zodiac.Regions
