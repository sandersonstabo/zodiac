import Zodiac.Interior.Minimum

namespace Zodiac.Interior

open Rotation Clues

def ExactChoices (k : Key Char) (choices : List Mask) :=
  ∀ m, m ∈ choices ↔ m ∈ options ∧ CanUse k m

def Complete : Prop :=
  ExactChoices k₁ choices₁ ∧ ExactChoices k₂ choices₂ ∧
  ExactChoices k₃ choices₃ ∧ ExactChoices k₄ choices₄

end Zodiac.Interior
