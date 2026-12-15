import Zodiac.Clues.Exclusions

namespace Zodiac.Clues

open Rotation

def conflict (p q : Mark) : Bool := decide (¬allowed p q)

def disjoint : Nat → Mask → Nat
  | 0, _ => 0
  | _+1, [] => 0
  | n+1, p :: rest =>
    match rest.find? (conflict p) with
    | none => disjoint n rest
    | some q => 1 + disjoint n (rest.erase q)

def Inside (xs : Mask) : Prop := ∀ p ∈ xs, p.1 ∈ z13 ++ z32

instance (xs : Mask) : Decidable (Inside xs) := by unfold Inside; infer_instance

theorem reordered (k : Key Char) {xs ys : Mask} (h : xs.Perm ys) :
    mismatches k xs = mismatches k ys := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    simp only [mismatches,List.map_cons,List.sum_cons] at *
    omega
  | swap =>
    simp only [mismatches,List.map_cons,List.sum_cons]
    omega
  | trans _ _ l r => exact l.trans r

theorem disjoint_bound {k : Key Char} (valid : Cycling k) (n : Nat) (m : Mask) (inside : Inside m) :
    disjoint n m ≤ mismatches k m := by
  induction n generalizing m with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases m with
    | nil => exact Nat.zero_le _
    | cons a xs =>
      have tail : Inside xs := fun p hp => inside p (List.mem_cons_of_mem _ hp)
      rw [disjoint]
      cases h : xs.find? (conflict a) with
      | none =>
        have le := ih xs tail
        simp only [mismatches, List.map_cons, List.sum_cons] at le ⊢
        omega
      | some b =>
        have mem := List.mem_of_find?_eq_some h
        have le := ih (xs.erase b) (fun p hp => tail p (List.mem_of_mem_erase hp))
        have bound : 1 ≤ (if k a.1 = a.2 then 0 else 1) + (if k b.1 = b.2 then 0 else 1) := by
          have ne : ¬allowed a b := of_decide_eq_true (show conflict a b = true from List.find?_some h)
          by_cases ha : k a.1 = a.2
          · have hb : k b.1 ≠ b.2 := fun hb =>
              ne (pair_ok valid (inside a (by simp)) (tail b mem) ha hb)
            simp [hb]
          · simp [ha]
        rw [reordered k ((List.perm_cons_erase mem).cons a)]
        simp only [mismatches, List.map_cons, List.sum_cons] at le ⊢
        omega

def promised (a b : Word) := (placements a b).map fun m => observations "ALFREDENEUMAN" "" ++ m

def ExactRotationCost (evidence : List Mask) (n : Nat) : Prop :=
  (∀ k : Key Char, Cycling k → ∀ m ∈ evidence, n ≤ mismatches k m) ∧
  ∃ k : Key Char, Cycling k ∧ ∃ m ∈ evidence, mismatches k m = n

def NeumanRotation : Prop :=
  ExactRotationCost (promised angle distance) 5 ∧
  ExactRotationCost (promised distance angle) 6 ∧
  ExactRotationCost [observations "ALFREDENEUMAN" "INCHES"] 5

def LowerBound (evidence : List Mask) (n : Nat) : Prop :=
  ∀ m ∈ evidence, Inside m ∧ n ≤ disjoint m.length m

instance (evidence : List Mask) (n : Nat) : Decidable (LowerBound evidence n) := by
  unfold LowerBound
  infer_instance

theorem universal {evidence : List Mask} {n : Nat} (check : LowerBound evidence n)
    (k : Key Char) (valid : Cycling k) :
    ∀ m ∈ evidence, n ≤ mismatches k m := by
  intro m hm
  obtain ⟨seen, le⟩ := check m hm
  exact Nat.le_trans le (disjoint_bound valid _ _ seen)

set_option maxRecDepth 14000
set_option maxHeartbeats 26000000

theorem firstBound : LowerBound (promised angle distance) 5 := by decide +kernel
theorem otherBound : LowerBound (promised distance angle) 6 := by decide +kernel
theorem endingBound : LowerBound [observations "ALFREDENEUMAN" "INCHES"] 5 := by decide +kernel

end Zodiac.Clues
