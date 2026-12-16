import Zodiac.Repairs.Interval
import Zodiac.Placement.Bounds

namespace Zodiac.Repairs

open Rotation Clues Interior Partial Placement

def penaltyAt (k : Key Char) (q : Mark) :=
  if q.1 ∈ z13 then if k q.1 = q.2 then 0 else 1
  else if q.2 ∈ (blocked q.1).map k then 1
  else if q.1 ∈ z32.take 7 ∧ q.2 = k '[' ∧ ∃ i ∈ three, k i = k '[' then 1 else 0

def estimate (k : Key Char) (m : Mask) := (m.map (penaltyAt k)).sum

theorem each {k j : Key Char} (hj : Completion k j)
    (q : Mark) (seen : q.1 ∈ z32) : penaltyAt k q ≤ if j q.1 = q.2 then 0 else 1 := by
  unfold penaltyAt
  by_cases eq : j q.1 = q.2
  · rw [ite_eq_left eq]
    split
    next h => simp [← hj.2 _ h,eq]
    next h =>
      split
      next bad =>
        obtain ⟨d,hd,letter⟩ := List.mem_map.mp bad
        have both := List.mem_append_right z13 seen
        obtain ⟨old,conflict⟩ := blocks q.1 both h d hd
        have good := pair_ok (p := q) (q := (d,q.2)) hj.1 both (List.mem_append_left _ old) eq
          ((hj.2 _ old).trans letter)
        exact (conflict (by simpa [allowed] using good)).elim
      split
      next h =>
        obtain ⟨start,letter,i,hi,hook⟩ := h
        have old : i ∈ z13 := (show three ⊆ z13 by decide +kernel) hi
        have changed := hj.2 '[' (by decide +kernel)
        exact (predecessor j hj.1 i hi ((hj.2 _ old).trans (hook.trans changed.symm)) q.1 start
          (eq.trans (letter.trans changed.symm))).elim
      exact Nat.le_refl _
  rw [ite_eq_right eq]
  repeat' first | split | decide

theorem limit {k j : Key Char} (hj : Completion k j)
    (m : Mask) (seen : ∀ q ∈ m, q.1 ∈ z32) : estimate k m ≤ mismatches j m := by
  induction m with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    have rest := ih (fun t ht => seen t (List.mem_cons_of_mem _ ht))
    exact Nat.add_le_add (each hj _ (seen _ (by simp))) rest

end Zodiac.Repairs
