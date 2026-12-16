import Zodiac.Bounds.Statements

namespace Zodiac.Bounds

open Spacing

theorem arc : Arc := by
  simp only [Arc,Encloses,token,score,Nat.one_mul]
  intros
  omega

theorem plain (x y : Counts) :
    score 1 (append x y) = score 1 x * y.exactWays + x.exactWays * y.oneWay := by
  simp [append,score,Nat.add_mul]
  omega

theorem mono {x u : Counts} (h : Encloses x u) (y : Counts) :
    score 1 (append x y) ≤ score 1 (append u y) := by
  rw [plain,plain]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h.2) (Nat.mul_le_mul_right _ h.1)

theorem commute (x y : Counts) : append x y = append y x := by
  simp only [append,Nat.mul_comm,Nat.add_comm]

theorem compose : Compose := by
  intro x y u v a b
  refine ⟨Nat.mul_le_mul a.1 b.1, Nat.le_trans (mono a y) ?_⟩
  rw [commute,commute u v]
  exact mono b u

theorem sum {x u y v : Counts} (a : Encloses x u) (b : Encloses y v) :
    Encloses (add x y) (add u v) := by
  simp only [Encloses,add,score,Nat.one_mul] at *
  omega

theorem self (x : Counts) : Encloses x x := ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem terms {xs us : List Counts} (h : Together Encloses xs us) :
    Encloses (product xs) (product us) := by
  induction h with
  | nil => exact self _
  | cons a _ ih => exact compose _ _ _ _ a ih

theorem paths : Paths := by
  intro xs us h
  induction h with
  | nil => exact self _
  | cons a _ ih => exact sum (terms a) ih

theorem formula (x : Counts) (k : Nat) :
    score (k+1) x = k*x.exactWays + score 1 x := by
  simp [score,Nat.add_mul,Nat.add_assoc]

theorem wide : Wide := by
  intro x u k h
  rw [formula]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h.1) h.2

theorem floor : Floor := by
  intro x u k _ _ h positive
  refine ⟨fun l => Nat.le_trans l h.1,fun l => Nat.le_trans l ?_⟩
  cases k with
  | zero => omega
  | succ k => rw [formula u]; exact wide x u k h

end Zodiac.Bounds
