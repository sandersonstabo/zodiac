import Zodiac.Partial.Statements
import Zodiac.Rotation.Groups

namespace Zodiac.Interior

open Rotation Clues Partial

def repeated := "AN0M".toList
def single := "EzK[".toList
def three := "EzK".toList
def labels := "RADINSCHE".toList
def radians := "RADIANS".toList
def inches := "INCHES".toList
def options := placements radians inches ++ placements inches radians

structure Plan where
  mask : Mask
  avoid : Word

def d : Plan := ⟨place radians inches 11 0, "D".toList⟩
def h : Plan := ⟨place inches radians 10 0, "H".toList⟩
def c : Plan := ⟨place inches radians 11 0, "C".toList⟩
def rs : Plan := ⟨place radians inches 13 0, "RS".toList⟩
def plans := [d,h,c,rs]

def Free (k : Key Char) := ∀ j ∈ repeated, k j ∉ labels
def Ready (k : Key Char) (p : Plan) := ∀ j ∈ three, k j ∉ p.avoid

def CanUse (k : Key Char) (m : Mask) :=
  ∃ other : Key Char, Cycling other ∧ (∀ j ∈ z13, other j = k j) ∧ Matches other m

def Outside (m : Mask) :=
  ∀ a ∈ labels, ∃ j ∈ z32, j ∉ z13 ∧ (j,a) ∈ m

def Compatibility : Prop :=
  ∀ k : Key Char, ∀ p ∈ plans,
    CanUse k p.mask ↔ Extendable k ∧ Free k ∧ Ready k p

def Four : Prop :=
  ∀ k : Key Char, Extendable k ∧ Free k ↔ ∃ p ∈ plans, CanUse k p.mask

def Characterization : Prop :=
  ∀ k : Key Char, Extendable k ∧ Free k ↔
    ∃ m ∈ options, Outside m ∧ CanUse k m

def Adjacent : Prop :=
  ∀ k : Key Char, Extendable k → Free k →
    ∃ other : Key Char, Cycling other ∧ (∀ j ∈ z13, other j = k j) ∧
      ∃ i ∈ [10,11,13], ((z32.map other).drop i).take 13 ∈ [radians ++ inches,inches ++ radians]

end Zodiac.Interior
