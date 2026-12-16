import Zodiac.Window.Words

namespace Zodiac.Window

open Rotation Runs Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {x v : Word}

variable {s : Tones} {o n a : Char}

theorem monotonePick (h : pick pad v true o) : pick pad v false o := by
  rcases h with h|⟨l,d⟩
  · exact .inl h
  exact .inr ⟨l,fun h => d (List.take_subset_take_left v (by decide : firstSet false ≤ firstSet true) h)⟩

theorem apartPick {r : Bool} (h : pick pad v r n) : n ∉ v.take 1 := by
  intro hn
  rcases h with ⟨_,d⟩|⟨_,d⟩
  · exact d (List.take_subset 1 v hn)
  exact d (List.take_subset_take_left v (by cases r <;> decide : 1 ≤ firstSet r) hn)

theorem nonzero {α : Type} {P : α → Prop} {n : Nat} (h : Size P n) : 0 < n ↔ ∃ a, P a := by
  obtain ⟨xs,_,rfl,mem⟩ := h
  constructor
  · intro lt
    obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos lt
    exact ⟨a,(mem a).mp ha⟩
  rintro ⟨a,ha⟩
  exact List.length_pos_of_mem ((mem a).mpr ha)

theorem uniquePick (hv : toneWord pad s v) (ho : pick pad v true o) :
    options pad false s = 1 ↔ ∀ n, pick pad v false n → n = o := by
  obtain ⟨xs,nd,len,mem⟩ := optionsCorrect false hv
  have h := (mem o).mpr (monotonePick ho)
  rw [← len]
  constructor
  · intro eq
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp eq
    intro n hn
    exact (List.eq_of_mem_singleton ((mem n).mpr hn)).trans (List.eq_of_mem_singleton h).symm
  intro one
  have less := nd.length_le_of_subset (l₂ := [o])
    (fun {a} ha => List.mem_singleton.mpr (one a ((mem a).mp ha)))
  have more := List.length_pos_of_mem h
  simpa using (show xs.length = [o].length from by simp at less ⊢; omega)

theorem nineChoices (hv : toneWord pad s v) (first : v.take 1 = [a]) (ho : pick pad v true o) :
    Size (fun n => (n ∈ v.take 1 ∨ pick pad v false n) ∧ o ≠ n) (options pad false s) := by
  have haveA := Size.single a
  have haveB := optionsCorrect false hv
  have combined := haveA.union haveB (by
    rintro n rfl hn
    exact apartPick hn (by simp [first]))
  have out := combined.diff (Size.single o) (by
    rintro n rfl
    exact .inr (monotonePick ho))
  rw [Nat.add_comm,Nat.add_sub_cancel] at out
  apply out.transport
  intro n
  simp [first,eq_comm]

theorem pairChoices (hv : toneWord pad s v) (first : v.take 1 = [a]) (l : v.take 1 ⊆ long) :
    Size (fun p : Char × Char => permitted pad v p.1 p.2)
      (options pad true s * options pad false s) := by
  let B := fun o (p : Char × Char) =>
    ∃ n, ((n ∈ v.take 1 ∨ pick pad v false n) ∧ o ≠ n) ∧ (o,n) = p
  have h := bundle (optionsCorrect true hv) B
    (fun o ho => (nineChoices hv first ho).image (fun n => (o,n))
      (by intro n _ m _ h; exact (Prod.mk.inj h).2)) (by
        rintro o _ p _ q ⟨n,_,rfl⟩ ⟨m,_,eq⟩
        exact (Prod.mk.inj eq.symm).1)
  apply h.transport
  rintro ⟨o,n⟩
  simp [B,permitted,l]

end Zodiac.Window
