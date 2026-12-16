import Zodiac.Truncation.Grid

namespace Zodiac.Truncation

def multiply (u : Nat) (p q : Nat × Nat) :=
  advance u q.1 q.2 p

def brackets (u x e : Nat) (p : Nat × Nat) :=
  p.1*u^e ≤ x^e*u ∧ x^e*u ≤ p.2*u^e

def power (u x n : Nat) : Nat × Nat :=
  if n = 0 then (u,u)
  else
    let p := power u x (n/2)
    let s := multiply u p p
    if n%2 = 0 then s else multiply u s (x,x)
termination_by n
decreasing_by omega

def PowerBounds : Prop := ∀ u x n, 0 < u → brackets u x n (power u x n)

def radix := 6277101735386680763835789423207666416102355444464034512896
def rootLow := 6277097384432818718493448920822133509422715358582525434880
def rootHigh := 6277097384432818718493448920822133509422715358582525434944

def Millionth : Prop := radix = 2^192 ∧ interval 1000000 radix 1 rootLow rootHigh

variable {u x n m : Nat}

theorem multiplyBounds {p q : Nat × Nat} (pos : 0 < u) (left : brackets u x n p)
    (right : brackets u x m q) : brackets u x (n+m) (multiply u p q) := by
  let r := multiply u p q
  have down : r.1*u ≤ p.1*q.1 := Nat.div_mul_le_self _ _
  have ceil : p.2*q.2 ≤ r.2*u := up _ pos
  constructor
  · apply Nat.le_of_mul_le_mul_right _ pos
    calc
      r.1*u^(n+m)*u = (r.1*u)*u^(n+m) := by ac_rfl
      _ ≤ (p.1*q.1)*u^(n+m) := Nat.mul_le_mul_right _ down
      _ = (p.1*u^n)*(q.1*u^m) := by rw [Nat.pow_add]; ac_rfl
      _ ≤ (x^n*u)*(x^m*u) := Nat.mul_le_mul left.1 right.1
      _ = x^(n+m)*u*u := by rw [Nat.pow_add]; ac_rfl
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    x^(n+m)*u*u = (x^n*u)*(x^m*u) := by rw [Nat.pow_add]; ac_rfl
    _ ≤ (p.2*u^n)*(q.2*u^m) := Nat.mul_le_mul left.2 right.2
    _ = (p.2*q.2)*u^(n+m) := by rw [Nat.pow_add]; ac_rfl
    _ ≤ (r.2*u)*u^(n+m) := Nat.mul_le_mul_right _ ceil
    _ = r.2*u^(n+m)*u := by ac_rfl

theorem powerBounds : PowerBounds := by
  intro u x n pos
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [power]
    split
    · subst n
      simp [brackets]
    have child := ih (n/2) (by omega)
    have sq := multiplyBounds pos child child
    have base : brackets u x 1 (x,x) := by simp [brackets]
    dsimp only
    split
    · have e : n/2+n/2 = n := by omega
      rw [e] at sq
      exact sq
    have e : n/2+n/2+1 = n := by omega
    have result := multiplyBounds pos sq base
    rw [e] at result
    exact result

theorem rootCheck :
    (power radix rootLow 1000000).2 * 2 ≤ radix ∧
    radix ≤ (power radix rootHigh 1000000).1 * 2 := by decide +kernel

theorem halfRoot {l h : Nat} (pos : 0 < u)
    (lo : (power u l n).2 * 2 ≤ u) (hi : u ≤ (power u h n).1 * 2) :
    interval n u 1 l h := by
  have low := (powerBounds u l n pos).2
  have high := (powerBounds u h n pos).1
  constructor
  · apply Nat.le_of_mul_le_mul_right _ pos
    calc
      l^n * 2^1 * u = l^n * u * 2 := by rw [Nat.pow_one]; ac_rfl
      _ ≤ (power u l n).2 * u^n * 2 := Nat.mul_le_mul_right _ low
      _ = u^n * ((power u l n).2 * 2) := by ac_rfl
      _ ≤ u^n * u := Nat.mul_le_mul_left _ lo
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    u^n * u ≤ u^n * ((power u h n).1 * 2) := Nat.mul_le_mul_left _ hi
    _ = (power u h n).1 * u^n * 2 := by ac_rfl
    _ ≤ h^n * u * 2 := Nat.mul_le_mul_right _ high
    _ = h^n * 2^1 * u := by rw [Nat.pow_one]; ac_rfl

theorem millionth : Millionth :=
  ⟨by decide +kernel,halfRoot (by decide +kernel) rootCheck.1 rootCheck.2⟩

end Zodiac.Truncation
