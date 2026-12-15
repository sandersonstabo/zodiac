import Zodiac.Placement.Costs
import Zodiac.Clues.Cost

namespace Zodiac.Placement

open Rotation Alphabet Clues

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def blocked (c : Char) : Word :=
  if c = 'C' ∨ c = 'O' then "AENz0KM".toList
  else if c = '9' then "AN0KM".toList
  else "AN0M".toList

theorem blocks : ∀ c ∈ z13 ++ z32, c ∉ z13 → ∀ d ∈ blocked c,
    d ∈ z13 ∧ ¬ NoDouble [c,d] := by decide +kernel

def decode (w : String) (c : Char) := w.toList.getD (z13.idxOf c) ' '

theorem decoded {w : String} {k : Key Char} (h : z13.map k = w.toList) {d : Char} (hd : d ∈ z13) :
    decode w d = k d := by
  have lt := List.idxOf_lt_length_iff.mpr hd
  rw [decode,← h,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem lt,
      List.getElem_idxOf lt]
  rfl

def penalty (w : String) (p : Mark) : Nat :=
  if p.1 ∈ z13 then if decode w p.1 = p.2 then 0 else 1
  else if p.2 ∈ (blocked p.1).map (decode w) then 1 else 0

def bound (w : String) (m : Mask) := (m.map (penalty w)).sum

theorem term {w : String} {k : Key Char} (valid : Cycling k) (text : z13.map k = w.toList)
    (p : Mark) (inside : p.1 ∈ z13 ++ z32) :
    penalty w p ≤ if k p.1 = p.2 then 0 else 1 := by
  unfold penalty
  split
  next seen => simp [decoded text seen]
  next fresh =>
    split
    next same =>
      obtain ⟨d,inList,eq⟩ := List.mem_map.mp same
      obtain ⟨seen,forbid⟩ := blocks p.1 inside fresh d inList
      rw [decoded text seen] at eq
      split
      next exactMatch =>
        have good := pair_ok (p := p) (q := (d,p.2)) valid inside
          (List.mem_append_left _ seen) exactMatch eq
        exact (forbid (by simpa [allowed] using good)).elim
      next => exact Nat.le_refl _
    next => exact Nat.zero_le _

theorem lower {w : String} {k : Key Char} (valid : Cycling k) (text : z13.map k = w.toList)
    (m : Mask) (inside : Inside m) : bound w m ≤ mismatches k m := by
  induction m with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have rest := ih (fun x hx => inside x (List.mem_cons_of_mem _ hx))
    exact Nat.add_le_add (term valid text p (inside _ (by simp))) rest

end Zodiac.Placement
