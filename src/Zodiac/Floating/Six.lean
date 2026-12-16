import Zodiac.Floating.Tight
import Zodiac.Window.Anchor

namespace Zodiac.Floating

open Rotation Runs Window Inverse

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {joint : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

def Reduced : Prop :=
  ∀ k, simple k → run k 0 25 6 → viable true k [k '9',k 'O']

def Optimal : Prop :=
  ∀ ext, ∃ k, alphabetic k ∧ simple k ∧ run k 0 25 (width ext) ∧
    ∀ e, viable true k e → (if ext then 2 else 3) ≤ e.length

theorem reduced : Reduced := by
  intro k s h a absent
  have c : k 'C' = k 'A' := (h.2.2 0 (by decide)).symm
  have l : k 'L' = k 'N' := (h.2.2 2 (by decide)).symm
  have p : k 'P' = k '0' := (h.2.2 4 (by decide)).symm
  have w : k 'W' = k 'K' := (h.2.2 5 (by decide)).symm
  have u : k 'A' ∉ [k 'E',k 'N',k 'z',k '0',k 'K'] := by
    have f : ∀ b ∈ ['E','N','z','0','K'], k 'A' ≠ k b := by
      intro b hb eq
      have r := s 'A' (by decide +kernel) b
        ((by decide +kernel : ['E','N','z','0','K'] ⊆ z13) hb) eq
      exact (by decide +kernel : 'A' ∉ ['E','N','z','0','K']) (r.symm ▸ hb)
    simp at f ⊢
    grind
  rw [criterion _ _ (fun _ => s)]
  change ¬ ((a = k 'C' ∧ a ∈ [k 'E',k 'L',k 'z',k 'P',k 'W']) ∨
    (a = k 'O' ∧ a ∈ outside.map k) ∨
    (a ∈ [k 'C',k '9',k 'O'] ∧ a ∈ [k 'N',k '0',k 'K']))
  simp [c,l,p,w] at absent u ⊢
  grind

end Zodiac.Floating
