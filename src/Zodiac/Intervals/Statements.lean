import Zodiac.Profiles.Statements
import Zodiac.Precedence.Census

namespace Zodiac.Intervals

open Counting Profiles Precedence

abbrev Location := Nat × Nat

def singletons := (List.range 32).filter fun i => ![0,1,5,13,25,31].contains i

def actualSites : Cells := [7,8,9,26,28]

def pair (n m : Nat) (p : Location) :=
  p.1+n ≤ 32 ∧ p.2+m ≤ 32 ∧ apart p.1 p.2 n m

def meets (p : Location) (n m j : Nat) := hits p.1 p.2 n m j

def compulsory (s : Cells) :=
  ∀ p : Location, pair 10 9 p →
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ meets p 10 9 x ∧ meets p 10 9 y

def outside (s : Cells) (p : Location) :=
  placed "RADIANS".toList "INCHES".toList p.1 p.2 ∧ ∀ x ∈ s, ¬meets p 7 6 x

def flexible (s : Cells) := ∃ n, 38 ≤ n ∧ Size (outside s) n

def eligible (s : Cells) := Pick singletons 5 s

def Fixed : Prop :=
  Size eligible 65780 ∧
  Size (fun s => eligible s ∧ compulsory s) 19002 ∧
  Size (fun s => eligible s ∧ compulsory s ∧ flexible s) 25 ∧
  eligible actualSites ∧ compulsory actualSites ∧ Size (outside actualSites) 38

end Zodiac.Intervals
