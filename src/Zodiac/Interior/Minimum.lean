import Zodiac.Interior.Statements

namespace Zodiac.Interior

open Rotation Clues

def sample (u v w hook : Char) : Key Char := fun j =>
  if j = 'A' then 'B' else if j = 'N' then 'F' else if j = '0' then 'G'
  else if j = 'M' then 'J' else if j = 'E' then u else if j = 'z' then v
  else if j = 'K' then w else hook

def k₁ := sample 'D' 'S' 'H' 'S'
def k₂ := sample 'D' 'C' 'H' 'C'
def k₃ := sample 'C' 'S' 'H' 'S'
def k₄ := sample 'R' 'D' 'C' 'C'

def choices₁ := [c.mask, place inches radians 11 1]
def choices₂ := [place radians inches 0 5, rs.mask]
def choices₃ := [d.mask, place radians inches 11 1]
def choices₄ := (List.range 4).map (place inches radians 10)

def Restrict (k : Key Char) (choices : List Mask) :=
  Extendable k ∧ Free k ∧ ∀ m ∈ options, CanUse k m → m ∈ choices

def Restrictions : Prop :=
  Restrict k₁ choices₁ ∧ Restrict k₂ choices₂ ∧ Restrict k₃ choices₃ ∧ Restrict k₄ choices₄

def Covers (menu : List Mask) :=
  menu ⊆ options ∧ ∀ k : Key Char, Extendable k → Free k → ∃ m ∈ menu, CanUse k m

def Minimal : Prop :=
  Covers (plans.map Plan.mask) ∧ (plans.map Plan.mask).length = 4 ∧
  ∀ menu : List Mask, Covers menu → 4 ≤ menu.length

def Predecessor : Prop :=
  ∀ k : Key Char, Cycling k → ∀ i ∈ three, k i = k '[' →
    ∀ j ∈ z32.take 7, k j ≠ k '['

end Zodiac.Interior
