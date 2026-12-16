import Zodiac.Intervals.Statements

namespace Zodiac.Intervals

variable {α : Type}

def digit (b : Bool) (n : Nat) : Nat := n*512+b.toNat

def pack (f : α → Bool) : List α → Nat
  | [] => 0
  | x::xs => digit (f x) (pack f xs)

theorem low (b : Bool) (n i : Nat) (small : i < 9) :
    (digit b n).testBit i = (b && decide (i = 0)) := by
  have h := Nat.testBit_mod_two_pow (digit b n) 9 i
  have eq : digit b n % 2^9 = b.toNat := by
    cases b <;> simp [digit] <;> omega
  rw [eq,decide_eq_true small,Bool.true_and] at h
  rw [←h]
  cases b
  · simp
  change (2^0 : Nat).testBit i = _
  rw [Nat.testBit_two_pow,Bool.true_and]
  simp [eq_comm]

theorem high (b : Bool) (n j : Nat) :
    (digit b n).testBit (9+j) = n.testBit j := by
  have eq : digit b n >>> 9 = n := by
    rw [Nat.shiftRight_eq_div_pow]
    cases b <;> simp [digit] <;> omega
  rw [←Nat.testBit_shiftRight,eq]

theorem bit (b : Bool) (n i : Nat) :
    (digit b n).testBit i =
      if i < 9 then b && decide (i = 0) else n.testBit (i-9) := by
  split
  · apply low <;> assumption
  conv => lhs; arg 2; rw [show i=9+(i-9) by omega]
  exact high b n (i-9)

theorem joint (f g : α → Bool) (xs : List α) :
    pack f xs &&& pack g xs = pack (fun x => f x && g x) xs := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [pack,←ih,Nat.testBit_and,bit]
    split <;> simp [Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

theorem either (f g : α → Bool) (xs : List α) :
    pack f xs ||| pack g xs = pack (fun x => f x || g x) xs := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [pack,←ih,Nat.testBit_or,bit]
    split <;> cases f x <;> cases g x <;> simp

theorem tally (f : α → Bool) (xs : List α) (small : xs.length < 511) :
    pack f xs % 511 = (xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have lt := List.length_filter_le f xs
    simp only [List.length_cons] at small
    specialize ih (by omega)
    simp only [pack,digit,List.filter_cons]
    cases b : f a <;> simp <;> omega

theorem identical (f g : α → Bool) (xs : List α)
    (same : ∀ x ∈ xs, f x = g x) : pack f xs = pack g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [pack,pack,same x (by simp),ih (fun y h => same y (by simp [h]))]

theorem packed (f : α → Bool) (xs : List α) (small : xs.length < 511) :
    pack f xs = pack (fun _ => true) xs ↔ ∀ x ∈ xs, f x = true := by
  constructor
  · intro h
    have eq := tally f xs small
    rw [h,tally _ _ small] at eq
    rw [List.filter_eq_self.mpr (by intros; rfl)] at eq
    exact List.filter_eq_self.mp (List.filter_sublist.eq_of_length eq.symm)
  exact identical _ _ _

end Zodiac.Intervals
