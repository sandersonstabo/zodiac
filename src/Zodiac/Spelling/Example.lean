import Zodiac.Spelling.Statements

namespace Zodiac.Spelling.Example

open Rotation Clues

def turns (w : Word) := [w,w.reverse]

def windows := (turns "COFFEE".toList).flatMap fun a =>
  (turns "OR".toList).flatMap fun b => (turns "OTHER".toList).map fun c => a ++ b ++ c

structure Choice where
  first : Word
  second : Word
  offset : Nat
  gap : Nat
  deriving DecidableEq

def Choice.mask (p : Choice) := place p.first p.second p.offset p.gap

def sites (a b : Word) := (List.range 20).flatMap fun i =>
  (List.range (20-i)).map fun gap => Choice.mk a b i gap

def trials := (turns "RADIANS".toList).flatMap fun a =>
  (turns "INCHES".toList).flatMap fun b => sites a b ++ sites b a

def source := "EEFFOCOROTHER".toList
def printed := "EEFFOCOROTFER".toList
def other := "EEHFOCOROTHER".toList
def target := Choice.mk "RADIANS".toList "INCHES".toList 9 6

def Fits (w : Word) (p : Choice) (r : Word) :=
  ∃ k : Key Char, Cycling k ∧ z13.map k = r ∧ mismatches k (z13.zip w) ≤ 1 ∧ Matches k p.mask

def Unique : Prop :=
  windows.length = 8 ∧ trials.length = 1680 ∧ source ∈ windows ∧ target ∈ trials ∧
  (∀ w ∈ windows, ∀ p ∈ trials, ∀ r,
    Fits w p r ↔ w = source ∧ p = target ∧ r = printed)

end Zodiac.Spelling.Example
