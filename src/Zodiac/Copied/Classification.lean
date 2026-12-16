import Zodiac.Copied.Trial

namespace Zodiac.Copied

open Rotation Runs Window Inverse
open Forward (Near clean fill edits)
open Whole (phrase masks guess)
open Exempt (value)

set_option maxRecDepth 32768
set_option maxHeartbeats 90000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {m u v w x y z : Word} {i j n : Nat} {a b c : Char}

variable {q : Choice}

theorem copy (e : ∀ c ∈ z13 ++ z32, k c = assignment q c) (u : a ∈ Partial.alphabet)
    (m : x ⊆ z13 ++ z32) :
    project k a x = project (trial a (q.1 == a) (q.2.1 == a) (q.2.2 == a)) a x := by
  have v : ' ' ∉ Partial.alphabet := by decide +kernel
  have p : ' ' ≠ a := fun h => v (h.symm ▸ u)
  apply List.filter_congr
  intro c r
  rw [e c (m r)]
  rcases sites c (m r) with s|rfl|rfl|rfl
  · unfold trial
    rw [observed q _ s]
  all_goals simp [trial,assignment,p]

theorem cycle (h : allowed q) (e : ∀ c ∈ z13 ++ z32, k c = assignment q c) :
    Overlap.joint z13 repaired k := by
  have sub : repaired ⊆ z13 ++ z32 := by decide +kernel
  intro a
  by_cases u : a ∈ Partial.alphabet
  · rw [copy e u (show z13 ⊆ z13 ++ z32 by simp),copy e u sub]
    obtain ⟨n,f,g⟩ := trialValid h u
    exact ⟨_,n,⟨4,f⟩,⟨4,g⟩⟩
  have t (w : Word) (s : w ⊆ z13 ++ z32) : project k a w = [] := by
    rw [project,List.filter_eq_nil_iff]
    intro d r
    have no : k d ≠ a := fun eq => u (eq ▸ typed h e d (s r))
    simp [no]
  rw [t z13 (by simp),t repaired sub]
  exact ⟨[],.nil,⟨0,List.nil_infix⟩,⟨0,List.nil_infix⟩⟩

theorem sufficient (h : allowed q) (e : ∀ c ∈ z13 ++ z32, k c = assignment q c) :
    alphabetic k ∧ works k repaired := by
  have g : repaired.map k = sentence := by
    rw [← decode q]
    apply List.map_congr_left
    exact fun _ m => e _ ((by decide +kernel : repaired ⊆ z13 ++ z32) m)
  exact ⟨typed h e,correction,g.symm ▸ member,cycle h e⟩

theorem classification : Classification := by
  intro k z
  constructor
  · rintro ⟨p,w⟩
    obtain ⟨rfl,b⟩ := necessary _ _ w
    exact ⟨rfl,restrictions b w.2.2 p,determined b⟩
  rintro ⟨rfl,h,e⟩
  exact sufficient h e

theorem attained : Attained := by
  have h : allowed ('B','G','J') := by
    unfold allowed
    decide +kernel
  have s : simple witnessKey := by
    unfold simple
    decide +kernel
  have v := sufficient (k:=witnessKey) h (fun _ _ => rfl)
  exact ⟨_,v.1,s,v.2,decode _⟩

end Zodiac.Copied
