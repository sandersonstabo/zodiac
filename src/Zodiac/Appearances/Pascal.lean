import Zodiac.Appearances.Statements

namespace Zodiac.Appearances

theorem none {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [binom]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [binom,ih (by omega),ih (by omega)]

theorem signedZero (n : Nat) : weight 0 n + weight 0 (n+1) = 0 := by
  have h : binom n 0 = 1 := by cases n <;> rfl
  simp only [weight,Nat.sub_zero,h,binom]
  split <;> split <;> omega

theorem signedStep (k n : Nat) : weight (k+1) n + weight (k+1) (n+1) = weight k n := by
  by_cases low : n < k
  · simp [weight,none low,none (show n < k+1 by omega),none (Nat.succ_lt_succ low)]
  simp only [weight,binom,Int.natCast_add]
  by_cases boundary : n = k
  · subst k
    simp [none (Nat.lt_succ_self n)]
  split <;> split <;> split <;> omega

theorem frequency : Frequency := by
  intro xs n
  induction xs generalizing n with
  | nil => cases n <;> simp [picks,binom]
  | cons x xs ih =>
    rw [picks,List.filter_append,List.length_append,List.filter_map,List.length_map]
    cases n with
    | zero =>
      rw [ih]
      have h : binom xs.length 0 = 1 := by cases xs.length <;> rfl
      simp [Function.comp_def,binom,h]
    | succ n =>
      have step (m : Nat) : (m+1 == n+1) = (m == n) := by simp
      simp only [Function.comp_def,List.length_cons,step,ih,binom]
      omega

end Zodiac.Appearances
