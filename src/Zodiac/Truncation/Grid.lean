import Zodiac.Truncation.Lists

namespace Zodiac.Truncation

def interval (n unit e a b : Nat) :=
  a ^ n * 2 ^ e ≤ unit ^ n ∧ unit ^ n ≤ b ^ n * 2 ^ e

def advance (unit l h : Nat) (p : Nat × Nat) :=
  (p.1 * l / unit,(p.2 * h + (unit-1)) / unit)

def grid (unit l h : Nat) : Nat → Nat × Nat
  | 0 => (unit,unit)
  | e+1 => advance unit l h (grid unit l h e)

def Grid : Prop :=
  ∀ n unit l h, 0 < unit → interval n unit 1 l h →
    ∀ e, interval n unit e (grid unit l h e).1 (grid unit l h e).2

def ExactFloor : Prop :=
  ∀ n unit e a b z k, 0 < n → 0 < z → interval n unit e a b → a/z = b/z →
    let q := (a/z)/(2^k)
    (q*z)^n * 2^(e+k*n) ≤ unit^n ∧ unit^n < ((q+1)*z)^n * 2^(e+k*n)

variable {n unit e a b l h z : Nat}

theorem up (v : Nat) (pos : 0 < unit) : v ≤ (v + (unit-1))/unit * unit := by
  have s := Nat.lt_mul_div_succ (v+(unit-1)) pos
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm unit] at s
  omega

theorem step (pos : 0 < unit) (bounds : interval n unit 1 l h)
    (prior : interval n unit e a b) :
    interval n unit (e+1) (advance unit l h (a,b)).1 (advance unit l h (a,b)).2 := by
  let p := advance unit l h (a,b)
  have down : p.1*unit ≤ a*l := Nat.div_mul_le_self _ _
  have ceil : b*h ≤ p.2*unit := up _ pos
  have nz : 0 < unit^n := Nat.pow_pos pos
  constructor
  · apply Nat.le_of_mul_le_mul_right _ nz
    calc
      p.1^n * 2^(e+1)*unit^n = (p.1*unit)^n*2^(e+1) := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ (a*l)^n*2^(e+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left down _)
      _ = (a^n*2^e)*(l^n*2^1) := by rw [Nat.mul_pow,Nat.pow_add]; ac_rfl
      _ ≤ unit^n*unit^n := Nat.mul_le_mul prior.1 bounds.1
  apply Nat.le_of_mul_le_mul_right _ nz
  calc
    unit^n*unit^n ≤ (b^n*2^e)*(h^n*2^1) := Nat.mul_le_mul prior.2 bounds.2
    _ = (b*h)^n*2^(e+1) := by rw [Nat.mul_pow,Nat.pow_add]; ac_rfl
    _ ≤ (p.2*unit)^n*2^(e+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ceil _)
    _ = p.2^n * 2^(e+1)*unit^n := by rw [Nat.mul_pow]; ac_rfl

theorem gridBound : Grid := by
  intro n unit l h pos bounds e
  induction e with
  | zero => simp [grid,interval]
  | succ e ih =>
    rw [grid]
    exact step pos bounds ih

theorem exactFloor : ExactFloor := by
  intro n unit e a b z k pn pz ha agree
  let q := (a/z)/(2^k)
  have pos : 0 < z*2^k := Nat.mul_pos pz (Nat.pow_pos (by decide))
  have eq : q = a/(z*2^k) := Nat.div_div_eq_div_mul a z (2^k)
  have eq' : q = b/(z*2^k) := by rw [← Nat.div_div_eq_div_mul,← agree]
  have left : q*(z*2^k) ≤ a := by rw [eq]; exact Nat.div_mul_le_self _ _
  have right : b < (q+1)*(z*2^k) := by
    rw [Nat.mul_comm,eq']
    exact Nat.lt_mul_div_succ _ pos
  have product (t : Nat) : (t*z)^n * 2^(e+k*n) = (t*(z*2^k))^n * 2^e := by
    rw [← Nat.mul_assoc t,Nat.mul_pow (t*z),Nat.pow_add,Nat.pow_mul]
    ac_rfl
  change (q*z)^n * 2^(e+k*n) ≤ unit^n ∧ unit^n < ((q+1)*z)^n * 2^(e+k*n)
  rw [product,product]
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left left n)) ha.1,
    Nat.lt_of_le_of_lt ha.2 (Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left right (Nat.ne_of_gt pn)) (Nat.pow_pos (by decide)))⟩

end Zodiac.Truncation
