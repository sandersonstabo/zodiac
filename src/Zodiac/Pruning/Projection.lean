import Zodiac.Pruning.Piece

namespace Zodiac.Pruning

open Rotation Turns

theorem reduction (p : Char → Bool) (d : Char) (absent : p d = false) (r : Word) :
    (cut d r).filter p = r.filter p := by
  rw [cut,List.filter_filter]
  apply List.filter_congr
  intro a _
  by_cases e : a = d
  · simp [e,absent]
  simp [e]

theorem smaller {s r : Word} (sub : s ⊆ r) (d : Char) : cut d s ⊆ cut d r := by
  intro a ha
  obtain ⟨mem,ne⟩ := List.mem_filter.mp ha
  exact List.mem_filter.mpr ⟨sub mem,ne⟩

theorem contracting (r s : Word) (nd : r.Nodup) (sub : s ⊆ r)
    (p : Char → Bool) (f : Nat → Nat) (law : contracts f) :
    penalty f (r.filter p) (s.filter p) ≤ penalty f r s := by
  by_cases h : ∃ d ∈ r, p d = false
  · obtain ⟨d,hd,gone⟩ := h
    have nd' : (cut d r).Nodup := nd.sublist List.filter_sublist
    have ih := contracting (cut d r) (cut d s) nd' (smaller sub d) p f law
    rw [reduction p d gone,reduction p d gone] at ih
    exact Nat.le_trans ih (piece nd hd f law s sub)
  have all (a : Char) (mem : a ∈ r) : p a = true :=
    by cases e : p a with
       | false => exact False.elim (h ⟨a,mem,e⟩)
       | true => rfl
  rw [List.filter_eq_self.mpr all,List.filter_eq_self.mpr (fun a ha => all a (sub ha))]
  exact Nat.le_refl _
termination_by r.length
decreasing_by
  have h := shrink nd hd
  omega

theorem projection : Projection := contracting

def charge (n : Nat) := if n > 0 then 1 else 0

theorem charges (s : List Nat) : (s.map charge).sum = (s.filter (· > 0)).length := by
  induction s with
  | nil => rfl
  | cons i t ih =>
    simp only [List.map_cons,List.sum_cons,List.filter_cons,charge,decide_eq_true_eq,ih]
    split <;> simp [Nat.add_comm]

theorem chargeLaw : contracts charge := by
  constructor
  · intro i j le
    unfold charge
    (repeat' split) <;> omega
  intro i j
  unfold charge
  (repeat' split) <;> omega

theorem costs : Costs := by
  intro r s nd sub p
  have skips := projection r s nd sub p id ⟨fun _ _ h => h,fun _ _ => Nat.le_refl _⟩
  have fees := projection r s nd sub p charge chargeLaw
  simp only [penalty,List.map_id,charges] at skips fees
  exact ⟨skips,fees⟩

end Zodiac.Pruning
