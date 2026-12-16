import Zodiac.Keyboard.Draws

namespace Zodiac.Keyboard

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

variable {α β : Type} {n j m : Nat} {xs : List α} {ys : List β}

variable [DecidableEq α] {rs : Board α}

def moment (n : Nat) (rs : Board α) (xs : List α) (j : Nat) :=
  total (draws n xs) (fun d => choose (score rs d) j)

theorem expand (n : Nat) (r : α → Bool) (rs : Board α) (xs : List α) (j : Nat) :
    moment (n+1) (r::rs) xs (j+1) =
      total xs (fun a => moment n rs (xs.erase a) (j+1)) +
      total xs (fun a => if r a then moment n rs (xs.erase a) j else 0) := by
  unfold moment
  rw [draws,flat,←add]
  apply replace
  intro a _
  rw [mapped,gate,←add]
  apply replace
  intro p _
  cases h : r a <;> simp [score,h,choose]

theorem finite {i : Nat} (h : rs.length < i) : rooks rs xs i = 0 := by
  induction rs generalizing i xs with
  | nil =>
    cases i with
    | zero => omega
    | succ => rfl
  | cons r rs ih =>
    rw [List.length_cons] at h
    cases i with
    | zero => omega
    | succ i =>
      simp only [rooks,ih (i := i+1) (by omega),ih (i := i) (by omega),ite_self,zero,Nat.add_zero]

theorem less (rs : Board α) (i : Nat) (eq : xs.length = n+1) (br : rs.length = n) (nd : xs.Nodup) :
    total xs (fun a => fact (n-i) * rooks rs (xs.erase a) i) =
      fact (n+1-i) * rooks rs xs i := by
  rw [mul,unused rs nd,eq]
  by_cases h : i ≤ n
  · have k : n+1-i = n-i+1 := by omega
    rw [k,fact,Nat.mul_comm (n-i+1) (fact _),Nat.mul_assoc]
  rw [finite (rs := rs) (xs := xs) (i := i) (by omega), Nat.mul_zero,Nat.mul_zero,Nat.mul_zero]

theorem matching (nd : xs.Nodup) (size : xs.length = n) (square : rs.length = n) (i : Nat) :
    moment n rs xs i = fact (n-i) * rooks rs xs i := by
  induction n generalizing xs rs i with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp square
    cases i <;> rfl
  | succ n ih =>
    cases i with
    | zero =>
      simp only [moment,choose,rooks,Nat.sub_zero,Nat.mul_one,allDraws size]
    | succ i =>
      cases rs with
      | nil => simp at square
      | cons r rs =>
        have smaller (a : α) (m : a ∈ xs) :=
          ih (nd.erase a) (by rw [List.length_erase_of_mem m,size]; omega)
            (rs := rs) (Nat.succ.inj square)
        rw [expand,rooks,Nat.mul_add]
        congr 1
        · refine Eq.trans ?_ (less rs (i+1) size (Nat.succ.inj square) nd)
          exact replace (fun a m => smaller a m _)
        rw [←mul]
        apply replace
        intro a h
        rw [smaller a h,Nat.succ_sub_succ_eq_sub]
        cases r a <;> simp

end Zodiac.Keyboard
