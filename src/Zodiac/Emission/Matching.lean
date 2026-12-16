import Zodiac.Emission.Shift

namespace Zodiac.Emission

open Counting

structure Wheel where
  size : Nat
  links : List (Nat × Nat)
  residual : List Nat
  used : List Nat

namespace Wheel

def Bounded (w : Wheel) :=
  0 < w.size ∧ (∀ p ∈ w.links, p.1 < w.size ∧ p.2 < w.size) ∧
  (∀ t ∈ w.residual, t < w.size) ∧ (∀ t ∈ w.used, t < w.size)

def legal (w : Wheel) (d : Nat) :=
  d < w.size ∧ (∀ p ∈ w.links, (p.1+d)%w.size = p.2) ∧
  ∀ a ∈ w.residual, (a+d)%w.size ∉ w.used

def excluded (w : Wheel) :=
  (w.residual.flatMap fun a => w.used.map fun b => offset w.size a b).eraseDups

def agrees (w : Wheel) (a b : Nat) (tail : List (Nat × Nat)) : Bool :=
  tail.all (fun p => offset w.size a p.1 == offset w.size b p.2) &&
    !(w.excluded.contains (offset w.size a b))

def ways (w : Wheel) :=
  match w.links with
  | [] => w.size - w.excluded.length
  | (a,b)::tail => if w.agrees a b tail then 1 else 0

end Wheel

def WheelCount : Prop := ∀ w : Wheel, w.Bounded → Size w.legal w.ways

def Across : List Wheel → List Nat → Prop
  | [], ds => ds = []
  | _::_, [] => False
  | w::ws, d::ds => w.legal d ∧ Across ws ds

def Combined : Prop :=
  ∀ ws : List Wheel, (∀ w ∈ ws, w.Bounded) →
    Size (Across ws) (ws.map Wheel.ways).prod

end Zodiac.Emission
