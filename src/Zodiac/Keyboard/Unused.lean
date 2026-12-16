import Zodiac.Keyboard.Sums

namespace Zodiac.Keyboard

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

variable {α β : Type} {n j m : Nat} {xs : List α} {ys : List β}

theorem tooHigh (h : n < j) : choose n j = 0 := by
  induction n generalizing j with
  | zero => cases j with
    | zero => omega
    | succ => rfl
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j => rw [choose,ih (by omega),ih (by omega)]

theorem diagonal (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose,ih,tooHigh (by omega)]

variable [DecidableEq α] {rs : Board α}

theorem beyond (high : xs.length < j) : rooks rs xs j = 0 := by
  induction rs generalizing xs j with
  | nil =>
    cases j with
    | zero => omega
    | succ => rfl
  | cons r tail ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [rooks,ih high,Nat.zero_add]
      refine Eq.trans (replace (g := fun _ => 0) ?_) (zero xs)
      intro a ha
      have size := List.length_erase_of_mem ha
      have lo := List.length_pos_of_mem ha
      rw [ih (by omega)]
      simp

theorem unused (rs : Board α) (nd : xs.Nodup) (i : Nat) :
    total xs (fun a => rooks rs (xs.erase a) i) = (xs.length-i) * rooks rs xs i := by
  induction rs generalizing xs i with
  | nil =>
    cases i with
    | zero => simp only [rooks,constant,Nat.sub_zero]
    | succ => simp only [rooks,zero,Nat.mul_zero]
  | cons r rest ih =>
    cases i with
    | zero => simp only [rooks,constant,Nat.sub_zero]
    | succ i =>
      simp only [rooks]
      rw [add,ih nd,Nat.mul_add]
      congr 1
      rw [exchange nd (fun a b => if r b then rooks rest ((xs.erase a).erase b) i else 0),←mul]
      apply replace
      intro b hb
      have h : total (xs.erase b) (fun a => if r b then rooks rest ((xs.erase a).erase b) i else 0) =
          (if r b then total (xs.erase b) (fun a => rooks rest ((xs.erase b).erase a) i) else 0) := by
        rw [gate]
        apply replace
        intro a _
        rw [List.erase_comm]
      rw [h,ih (nd.erase b),List.length_erase_of_mem hb]
      have e : xs.length-1-i = xs.length-(i+1) := by omega
      rw [e]
      cases r b <;> simp

end Zodiac.Keyboard
