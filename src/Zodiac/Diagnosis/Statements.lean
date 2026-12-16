import Zodiac.Controls.Statements
import Zodiac.Overlap.Statements

namespace Zodiac.Diagnosis

open Rotation Controls Overlap

set_option maxRecDepth 32768
set_option maxHeartbeats 108000000
set_option synthInstance.maxSize 2048

variable {α : Type} [DecidableEq α] {k : Key α} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

def sample (d : Code) (i : Nat) := ((signs d).drop i).take 13

def commonSigns (x y : Word) := x.eraseDups.filter fun s => s ∈ y

def five (x y : Word) :=
  (commonSigns x y).length == 5 && (commonSigns x y).all (fun c => y.count c == 1)

def separate (i j : Nat) := decide (i+13 ≤ j ∨ j+32 ≤ i)

def smallStarts (d : Code) := (List.range ((signs d).length-12)).filter fun i =>
  (sample d i).eraseDups.length ≤ 10

def pairs (d : Code) := (smallStarts d).flatMap fun i =>
  ((candidates d).filter fun j => separate i j && five (sample d i) (window d j)).map (i,·)

def removals (v : Word) := v :: ((List.range v.length).filterMap fun i =>
  if h : i < v.length then
    if 1 < v.count v[i] then some (v.eraseIdx i) else none
  else none)

def selected (d : Code) (i j : Nat) :=
  i+13 ≤ (signs d).length ∧ j+32 ≤ (signs d).length ∧
  (sample d i).eraseDups.length ≤ 10 ∧ matchesShape (window d j) = true ∧
  (i+13 ≤ j ∨ j+32 ≤ i) ∧ five (sample d i) (window d j) = true

def excision (v z : Word) :=
  z = v ∨ ∃ i, ∃ h : i < v.length, 1 < v.count v[i] ∧ z = v.eraseIdx i

def Coverage : Prop :=
  (pairs .first).length = 6 ∧ (pairs .second).length = 37 ∧
  (pairs .printed).length = 3 ∧
  ∀ d i j, (i,j) ∈ pairs d ↔ selected d i j

def Reject : Prop :=
  ∀ d i j, selected d i j → ∀ z, excision (window d j) z →
    ∀ k, (sample d i).map k = (sample d i).map (decode d) → z.map k = z.map (decode d) →
    ¬ joint (sample d i) z k

def Cut : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : Key α) x y i (h : i < y.length),
    joint x (y.eraseIdx i) k ↔
      (∀ a, a ≠ k y[i] → Common (project k a x) (project k a y)) ∧
      Common (project k (k y[i]) x)
        (project k (k y[i]) (y.take i) ++ project k (k y[i]) (y.drop (i+1)))

end Zodiac.Diagnosis
