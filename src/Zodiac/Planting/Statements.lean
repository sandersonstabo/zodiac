import Std

namespace Zodiac.Planting

variable {α : Type} [DecidableEq α]

def mass (m : List α) (w : α → Nat) := (m.map w).sum

def mapsTo (g : α → α) (x t : α) := decide (g x = t)

def accepts (m : List α) (g : α → α) (t : α) : Bool := decide (t ∈ m.map g)

def compatible (m : List α) (t : α) (draws : List (α → α)) :=
  draws.filter fun g => accepts m g t

def planted (u m : List α) (w : α → Nat) (g : α → α) :=
  mass u fun t => if accepts m g t then w t else 0

structure Design (u m : List α) (draws : List (α → α)) (h : Nat) : Prop where
  distinct : u.Nodup
  unique : m.Nodup
  subset : m ⊆ u
  permutes : ∀ g ∈ draws, (u.map g).Perm u
  balanced : ∀ x ∈ u, ∀ t ∈ u, (draws.filter fun g => mapsTo g x t).length = h

def Calibration : Prop :=
  ∀ {α : Type} [DecidableEq α] (u m : List α) (draws : List (α → α)) (h : Nat),
    Design u m draws h → ∀ w : α → Nat,
    (∀ t ∈ u, (compatible m t draws).length = m.length * h) ∧
    (∀ g ∈ draws, planted u m w g = mass (m.map g) w) ∧
    mass draws (planted u m w) = m.length * h * mass u w ∧
    u.length * mass draws (planted u m w) = draws.length * (m.length * mass u w)

def tail (u m : List α) (w : α → Nat) (k : Nat) (g : α → α) :=
  decide (k * (m.length * mass u w) ≤ u.length * mass (m.map g) w)

def Bound : Prop :=
  ∀ {α : Type} [DecidableEq α] (u m : List α) (draws : List (α → α)) (h : Nat),
    Design u m draws h → ∀ w : α → Nat, 0 < m.length → 0 < mass u w → ∀ k,
      (draws.filter (tail u m w k)).length * k ≤ draws.length

end Zodiac.Planting
