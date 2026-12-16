import Zodiac.Floating.Statements

namespace Zodiac.Floating

open Rotation Runs Window Inverse

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {joint : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

theorem sameWheel (few : sparse v) (one : u.length ≤ 1) (nd : w.Nodup)
    (members : ∀ c, c ∈ w ↔ c ∈ u ∨ c ∈ v) :
    (∃ t : Word, t.Nodup ∧ Fragment t u ∧ Fragment t v) ↔ steps v w.length := by
  have left : u ⊆ w := fun {a} h => (members a).mpr (.inl h)
  have right : v ⊆ w := fun {a} h => (members a).mpr (.inr h)
  constructor
  · rintro ⟨t,nt,tu,tv⟩
    by_cases openEnd : v.Nodup
    · intro i j hi hj lt eq
      have same := openEnd.getElem_inj.mp eq
      omega
    have inside := (closedWheel nt tv openEnd).2
    have bound := nt.length_le_of_subset (List.Subset.trans inside right)
    have other : w ⊆ t := by
      intro a h
      rcases (members _).mp h with a|b
      · exact mem_fragment tu a
      exact mem_fragment tv b
    rw [Nat.le_antisymm (nd.length_le_of_subset other) bound]
    exact toSteps nt tv few
  intro h
  by_cases enough : w.length ≤ v.length
  · have covered := full h enough right (Nat.le_refl _)
    have part := tinyInside one (List.Subset.trans left covered)
    have size := List.length_take_of_le enough
    refine ⟨_,before h,⟨1,?_⟩,?_⟩
    · simpa [copies] using part
    by_cases pos : 0 < w.length
    · exact Slots.phaseTo (by omega) (toPeriod h (List.Subset.trans right covered) enough)
    have none : v = [] := by
      have sub := List.Subset.trans right covered
      rw [show w.length = 0 from by omega] at sub
      cases v with
      | nil => rfl
      | cons a t => simp at sub
    exact ⟨0,by simp [none,copies]⟩
  have nv : v.Nodup := by
    have t := before h
    rwa [List.take_of_length_le (by omega : v.length ≤ w.length)] at t
  let rest := w.filter (fun c => !v.contains c)
  have total : w ⊆ v ++ rest := by
    intro c hc
    by_cases seen : c ∈ v <;> simp [rest,hc,seen]
  have unique : (v ++ rest).Nodup := by
    refine List.nodup_append.mpr ⟨nv,List.filter_sublist.nodup nd,?_⟩
    rintro a ha _ ht rfl
    simp [rest,ha] at ht
  have part := tinyInside one (List.Subset.trans left total)
  exact ⟨_,unique,⟨1,by simpa [copies] using part⟩,⟨1,by simpa [copies] using (List.infix_append_left (l₁ := v) (l₂ := rest))⟩⟩

theorem orderTest (f : joint = true → simple k) :
    coherent joint k a ↔ steps (project k a z32) (amount joint k a) := by
  have h : (project k a (headSigns joint)).length ≤ 1 := by
    cases joint
    · exact Nat.zero_le _
    exact tiny (f rfl) _
  have e : ∀ c, c ∈ project k a (supply joint) ↔
      c ∈ project k a (headSigns joint) ∨ c ∈ project k a z32 := by
    cases joint
    · simp [project,supply,headSigns,extra]
    exact content k a
  have n : (project k a (supply joint)).Nodup := by
    exact List.filter_sublist.nodup (by cases joint <;> decide +kernel : (supply joint).Nodup)
  have l := rankCount k a (supply joint) (supply joint).length
  rw [rank,List.take_length,List.take_of_length_le (by simp)] at l
  rw [amount,← l]
  exact sameWheel (tripleFree _ sparseLong k a) h n e

end Zodiac.Floating
