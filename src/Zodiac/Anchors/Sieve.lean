import Zodiac.Anchors.Statements
import Zodiac.Clues.Cost
import Zodiac.Interior.Restrictions

namespace Zodiac.Anchors

open Rotation Clues Interior

def passes (h : Mask) (p : Mark) := h.all fun q => decide (allowed p q)

def rejected (h m : Mask) := (m.filter fun p => !(passes h p)).length

def rest (h m : Mask) := m.filter (passes h)

def check (n : Nat) (h m : Mask) : Bool :=
  decide (n ≤ rejected h m) ||
    decide (n ≤ rejected h m + disjoint 13 (rest h m))

theorem discarded {k : Key Char} {h : Mask} (valid : Cycling k)
    (known : Matches k h) (seen : Inside h) (m : Mask) (hm : Inside m) :
    rejected h m + mismatches k (rest h m) ≤ mismatches k m := by
  induction m with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have tail := ih (fun t ht => hm t (List.mem_cons_of_mem _ ht))
    unfold rejected rest mismatches at tail ⊢
    cases hp : passes h p
    · have bad : k p.1 ≠ p.2 := by
        intro ok
        have accepted : passes h p = true :=
          List.all_eq_true.mpr fun q hq => decide_eq_true
            (pair_ok (p := p) valid (hm p (by simp)) (seen q hq) ok (known q hq))
        simp [hp] at accepted
      simp [hp,bad]
      omega
    simp [hp]
    omega

theorem sound {k : Key Char} {h : Mask} {n : Nat} (valid : Cycling k)
    (known : Matches k h) (seen : Inside h) (m : Mask) (hm : m ∈ options)
    (yes : check n h m = true) : n ≤ mismatches k m := by
  have inside : Inside m :=
    fun p hp => List.mem_append_right _ (Interior.inside _ hm _ hp)
  have key := discarded valid known seen _ inside
  have tail := disjoint_bound valid 13 (rest h m)
    (fun p hp => inside p (List.mem_filter.mp hp).1)
  simp only [check,Bool.or_eq_true,decide_eq_true_eq] at yes
  omega

end Zodiac.Anchors
