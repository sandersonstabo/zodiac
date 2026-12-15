import Zodiac.Profiles.Statements

namespace Zodiac.Profiles

open Counting

theorem fiber {α β : Type} {P : α → Prop} {n m : Nat} (h : Size P n) (F : α → β → Prop)
    (f : ∀ a, P a → Size (F a) m)
    (u : ∀ a, P a → ∀ b, P b → ∀ y, F a y → F b y → a = b) :
    Size (fun y => ∃ a, P a ∧ F a y) (n*m) := by
  obtain ⟨xs,nd,rfl,all⟩ := h
  have r := Size.constant nd F (fun a ha => f a ((all a).mp ha))
    (fun a ha b hb => u a ((all a).mp ha) b ((all b).mp hb))
  exact r.transport (fun y => by simp only [all])

theorem choose (cells : Cells) (h : cells.Nodup) (n : Nat) :
    Size (Pick cells n) (combinations cells.length n) := by
  induction cells generalizing n with
  | nil =>
    cases n with
    | zero => exact (Size.single []).transport (fun a => by simp [Pick,eq_comm])
    | succ n => exact Size.empty (fun a => by simp +contextual [Pick])
  | cons a xs ih =>
    obtain ⟨ha,nd⟩ := List.nodup_cons.mp h
    cases n with
    | zero => exact (Size.single []).transport (fun b => by simp +contextual [Pick,eq_comm])
    | succ n =>
      have add := (ih nd n).image (List.cons a)
        (fun x _ y _ e => (List.cons.inj e).2)
      have both := (ih nd (n+1)).union add (by
        rintro y sub ⟨z,_,rfl⟩
        exact ha (sub.1.subset (by simp)))
      apply both.transport
      intro y
      constructor
      · rintro (⟨s,l⟩|⟨z,⟨s,l⟩,rfl⟩)
        · exact ⟨s.cons a,l⟩
        exact ⟨s.cons_cons a,by simp [l]⟩
      rintro ⟨s,l⟩
      rcases List.sublist_cons_iff.mp s with sub | ⟨z,rfl,sub⟩
      · exact .inl ⟨sub,l⟩
      exact .inr ⟨z,⟨sub,by simpa using l⟩,rfl⟩

theorem selected {cells xs : Cells} (h : xs.Sublist cells) (nd : cells.Nodup) :
    cells.filter xs.contains = xs := by
  induction h with
  | slnil => rfl
  | @cons l r a s ih =>
    obtain ⟨ha,n⟩ := List.nodup_cons.mp nd
    have absent : a ∉ l := fun seen => ha (s.subset seen)
    simp [absent,ih n]
  | @cons_cons l r a s ih =>
    obtain ⟨ha,n⟩ := List.nodup_cons.mp nd
    have same : r.filter (a::l).contains = r.filter l.contains := by
      apply List.filter_congr
      intro i hi
      have ne : a ≠ i := fun e => ha (e.symm ▸ hi)
      simp [Ne.symm ne]
    simp [same,ih n]

theorem leftover {cells xs : Cells} (h : xs.Sublist cells) (nd : cells.Nodup) :
    (rest cells xs).length = cells.length-xs.length := by
  have l := (List.filter_append_perm xs.contains cells).length_eq
  rw [List.length_append,selected h nd] at l
  unfold rest
  omega

end Zodiac.Profiles
