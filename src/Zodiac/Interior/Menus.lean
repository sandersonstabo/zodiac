import Zodiac.Interior.Minimum

namespace Zodiac.Interior

open Clues

def c₁ : Plan := ⟨place inches radians 11 1,c.avoid⟩
def d₁ : Plan := ⟨place radians inches 11 1,d.avoid⟩
def h₁ : Plan := ⟨place inches radians 10 1,h.avoid⟩
def h₂ : Plan := ⟨place inches radians 10 2,h.avoid⟩

def menus : List (List Mask) :=
  [c,c₁].flatMap fun first => [d,d₁].flatMap fun middle =>
    [h,h₁,h₂].map fun last => [first.mask,rs.mask,middle.mask,last.mask]

def Classification : Prop :=
  menus.length = 12 ∧ menus.Nodup ∧
    (∀ s ∈ menus, ∀ t ∈ menus, s.Perm t → s = t) ∧
    (∀ menu, Covers menu ∧ menu.length = 4 ↔ ∃ row ∈ menus, menu.Perm row)

def Forced : Prop := ∀ menu, Covers menu → menu.length = 4 → rs.mask ∈ menu

end Zodiac.Interior
