import Zodiac.Retention.Witness

namespace Zodiac.Retention

open Rotation Runs Window Overlap

set_option maxRecDepth 32768
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {α : Type} [DecidableEq α] {f : Key α} {k : Key Char} {p : SizeProfile}
variable {x y z t w : Word} {a b c : Char} {i j n : Nat} {pad extend : Bool}

def nines := (subsets z13).filter (fun u => decide (u.length = 9 ∧
  u.count 'A' ≤ 1 ∧ u.count 'N' ≤ 1 ∧ u.count '0' ≤ 1))

def eights := (subsets z13).filter (fun u => decide (u.length = 8 ∧ u.Nodup))

def keepsFirst (u : Word) := u.take 6 == z13.take 6

def Lists : Prop :=
  nines.length = 12 ∧ nines.Nodup ∧ nines.filter keepsFirst = [longest] ∧
  eights.length = 24 ∧ eights.eraseDups.length = 20 ∧
    eights.filter keepsFirst = ["AENz0K[M".toList,"AENz0KM[".toList] ∧
  ∀ u, (u ∈ nines ↔ u.Sublist z13 ∧ u.length = 9 ∧ limited u) ∧
    (u ∈ eights ↔ u.Sublist z13 ∧ u.length = 8 ∧ u.Nodup)

theorem subsetIff : x ∈ subsets y ↔ x.Sublist y := by
  constructor
  · induction y generalizing x with
    | nil =>
      simp only [subsets,List.mem_singleton]
      rintro rfl
      exact List.Sublist.refl _
    | cons c t ih =>
      intro m
      rcases List.mem_append.mp m with a|b
      · exact List.Sublist.cons _ (ih a)
      obtain ⟨u,mu,rfl⟩ := List.mem_map.mp b
      exact List.Sublist.cons_cons _ (ih mu)
  intro h
  induction h with
  | slnil => simp [subsets]
  | cons _ _ ih => exact List.mem_append_left _ ih
  | cons_cons a _ ih => exact List.mem_append_right _ (List.mem_map_of_mem (f := (a :: ·)) ih)

theorem lists : Lists := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro u
  simp only [nines,eights,limited,List.mem_filter,decide_eq_true_eq,subsetIff,and_self]

end Zodiac.Retention
