import Zodiac.Copied.Alphabet

namespace Zodiac.Copied

open Rotation Runs Window Inverse
open Forward (Near clean fill edits)
open Whole (phrase masks guess)
open Exempt (value)

set_option maxRecDepth 32768
set_option maxHeartbeats 90000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {m u v w x y z : Word} {i j n : Nat} {a b c : Char}

def witnessKey := assignment ('B','G','J')

def options (s : Char) := if s = 'N' then 'O'::spare else if s = 'K' then alternatives else spare

theorem excluded : ∀ b ∈ "N0K".toList, ∀ a ∈ Partial.alphabet, a ∉ options b →
    ∃ c ∈ repaired, witnessKey c = a ∧ (exclusive b c ∨ exclusive c b) := by decide +kernel

theorem choose (h : repaired.map k = sentence) (g : Overlap.joint z13 repaired k) (s : alphabetic k)
    (m : b ∈ "N0K".toList) : k b ∈ options b := by
  have seen : b ∈ z13 := (by decide +kernel : "N0K".toList ⊆ z13) m
  apply Classical.byContradiction
  intro o
  obtain ⟨j,p,r,t⟩ := excluded b m _ (s b (List.mem_append_left _ seen)) o
  exact conflict g seen p t (r.symm.trans (known h p ('B','G','J')).symm)

theorem restrictions (h : repaired.map k = sentence) (g : Overlap.joint z13 repaired k) (s : alphabetic k) :
    allowed (selected k) :=
  ⟨choose h g s (b:='N') (by decide +kernel),
   choose h g s (b:='0') (by decide +kernel),
   choose h g s (b:='K') (by decide +kernel),
   Ne.symm (different g (a:='0') (b:='N') (by decide +kernel) (by decide +kernel)),
   different g (a:='0') (b:='K') (by decide +kernel) (by decide +kernel)⟩

end Zodiac.Copied
