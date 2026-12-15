import Zodiac.Rotation.Statements

namespace Zodiac.Misprint

open Rotation

abbrev Placement := Nat × Nat
abbrev Copy := Nat → Char
abbrev Site := Nat × Char

def original (i : Nat) := (z13 ++ z32).getD (i - 1) ' '

def short := List.range' 1 13
def long := List.range' 14 32

def mistakes (f : Copy) := (short ++ long).filter fun i => f i != original i

def layout (p : Placement) : Prop :=
  1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≤ 26 ∧ p.2 ≤ 27 ∧ (p.1 + 7 ≤ p.2 ∨ p.2 + 6 ≤ p.1)

def write (i : Nat) (w : Word) := (List.range' i w.length).zip w

def name := write 1 "ALFREDENEUMAN".toList

def words (p : Placement) :=
  write (13+p.1) "RADIANS".toList ++ write (13+p.2) "INCHES".toList

def Correct (f : Copy) (k : Key Char) (p : Placement) : Prop :=
  (∀ s ∈ name ++ words p, k (f s.1) = s.2) ∧
  ∀ l, Common (project k l (short.map f)) (project k l (long.map f))

def attains (p : Placement) (n : Nat) : Prop :=
  ∃ f k, Correct f k p ∧ (mistakes f).length = n ∧
    ∀ i ∈ short ++ long, f i ∈ z13 ++ z32 ∧ k (f i) ∈ "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList

def possible (p : Placement) : Prop :=
  (p.2 = 23 ∧ (p.1 = 15 ∨ p.1 = 16)) ∨
  (p.2 = 2 ∧ 11 ≤ p.1 ∧ p.1 ≤ 20) ∨
  (p.2 = 11 ∧ 17 ≤ p.1 ∧ p.1 ≤ 20) ∨
  (p.2 = 12 ∧ 18 ≤ p.1 ∧ p.1 ≤ 20)

def Forced (f : Copy) : Prop :=
  f (13+27) = '0' ∧
  ∃ a ∈ [1,12], ∃ n ∈ [3,11], ∃ m ∈ [8,13], (mistakes f).Perm [a,n,m,13+27]

def Classification : Prop :=
  (∀ p, layout p → ∀ f k, Correct f k p →
    4 ≤ (mistakes f).length ∧
    ((mistakes f).length = 4 → possible p ∧ (p.1 < p.2 → Forced f))) ∧
  (∀ p, possible p → layout p ∧ attains p 4)

end Zodiac.Misprint
