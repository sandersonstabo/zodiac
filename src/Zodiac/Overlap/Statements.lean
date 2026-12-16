import Zodiac.Rotation.Statements

namespace Zodiac.Overlap

open Rotation

set_option maxRecDepth 24576
set_option maxHeartbeats 72000000

variable {α : Type} [DecidableEq α] {k f : Key α} {x y z : Word} {a : α} {b c : Char}

def joint (x y : Word) (k : Key α) :=
  ∀ a, Common (project k a x) (project k a y)

def unique (x : Word) (k : Key α) :=
  ∀ s ∈ x, ∀ t ∈ x, k s = k t → s = t

def spare (x y : Word) (k f : Key α) :=
  (∀ s ∈ x, s ∉ y → ∀ t ∈ y, f s ≠ k t) ∧
  (∀ s ∈ x, s ∉ y → ∀ t ∈ x, t ∉ y → f s = f t → s = t)

def extend (y : Word) (k f : Key α) : Key α := fun s => if s ∈ y then k s else f s

def preserves (y : Word) (k g : Key α) := ∀ s ∈ y, k s = g s

def Constraint : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : Key α) x y, joint x y k → joint (retain y x) y k

def Equivalence : Prop :=
  ∀ {α : Type} [DecidableEq α] (k f : Key α) x y, spare x y k f →
    ((∃ g, preserves y k g ∧ joint x y g) ↔ joint (retain y x) y k)

def Injective : Prop :=
  ∀ {α : Type} [DecidableEq α] (k f : Key α) x y, spare x y k f →
    ((∃ g, preserves y k g ∧ joint x y g ∧ unique x g) ↔
      joint (retain y x) y k ∧ unique (retain y x) k)

end Zodiac.Overlap
