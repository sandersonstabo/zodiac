import Zodiac.LastRow.Statements

namespace Zodiac.Visible

open Rotation

abbrev Triple := Char × Char × Char

def letters := "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList

def grid {α β : Type} (s : List α) (t : List β) :=
  s.flatMap fun a => t.map (Prod.mk a)

def assignments : List Triple := grid letters (grid letters letters)

def present (w : Word) (x y z : Char) :=
  x ∈ w ∧ y ∈ w ∧ z ∈ w ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

def partialAt (k : Key Char) (x y z : Char) (a : Triple) : Key Char :=
  fun c => if c = x then a.1 else if c = y then a.2.1 else if c = z then a.2.2 else k c

def allowed (w : Word) (x y z : Char) (k h : Key Char) :=
  ∀ c ∈ w, if c = x ∨ c = y ∨ c = z then h c ∈ letters else h c = k c

def choices (w : Word) (x y z : Char) (k : Key Char) :=
  assignments.map fun a => w.map (partialAt k x y z a)

def certificate (w : Word) (x y z : Char) (k : Key Char) :=
  (choices w x y z k).length = 17576 ∧ (choices w x y z k).Nodup ∧
  ∀ v, v ∈ choices w x y z k ↔ ∃ h, allowed w x y z k h ∧ w.map h = v

def Exhaustion : Prop :=
  ∀ w x y z, present w x y z → ∀ k, certificate w x y z k

def Short : Prop :=
  z13.count 'N' = 2 ∧ z13.count '0' = 3 ∧ z13.count 'K' = 1 ∧
  ∀ k, certificate z13 'N' '0' 'K' k

def rank {α : Type} (s : List α) (score : α → Nat) (u : α) :=
  (s.filter fun v => decide (score u ≤ score v)).length

def tail {α : Type} (s : List α) (score : α → Nat) (n : Nat) :=
  s.filter fun v => decide (rank s score v ≤ n)

def Calibration : Prop :=
  ∀ (α : Type) (s : List α) (score : α → Nat) (n : Nat), (tail s score n).length ≤ n

def Family : Prop :=
  ∀ (α : Type) (s : List α) (scores : List (α → Nat)) (n : Nat),
    (s.filter fun v => scores.any fun score => decide (rank s score v ≤ n)).length ≤ scores.length * n

end Zodiac.Visible
