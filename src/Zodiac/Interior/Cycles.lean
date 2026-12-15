import Zodiac.Interior.Necessary

namespace Zodiac.Interior

open Rotation Clues Partial

def Check (s w : Word) :=
  w.Nodup ∧ List.IsInfix (retain s z13) (copies w 2) ∧
    List.IsInfix (retain s z32) (copies w 3)

instance (s w : Word) : Decidable (Check s w) := by unfold Check; infer_instance

def TryBoth (s t : Word) :=
  let extra := (retain t z32).eraseDups
  let before := retain s z13
  Check (s ++ t) (before ++ extra) ∨ Check (s ++ t) (before ++ extra.reverse)

instance (s t : Word) : Decidable (TryBoth s t) := by unfold TryBoth; dsimp; infer_instance

theorem checked {s t : Word} (ok : TryBoth s t) :
    Common (retain (s ++ t) z13) (retain (s ++ t) z32) := by
  rcases ok with h | h
  · exact ⟨_,h.1,⟨2,h.2.1⟩,⟨3,h.2.2⟩⟩
  · exact ⟨_,h.1,⟨2,h.2.1⟩,⟨3,h.2.2⟩⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def Local (p : Plan) :=
  ∀ a ∈ labels, ∀ s ∈ subsets single,
    (a ∈ p.avoid → ∀ j ∈ s, j ∉ three) → TryBoth s (fiber p.mask a)

instance (p : Plan) : Decidable (Local p) := by unfold Local; infer_instance

theorem firstD : Local d := by decide +kernel
theorem firstH : Local h := by decide +kernel
theorem firstC : Local c := by decide +kernel
theorem firstRS : Local rs := by decide +kernel

theorem certificate : ∀ p ∈ plans, Local p := by
  simp [plans]
  exact ⟨firstD,firstH,firstC,firstRS⟩

end Zodiac.Interior
