import Zodiac.Runs.Paint

namespace Zodiac.Runs

open Rotation

variable {t : Trio} {e z : Char} {p : SizeProfile} {m : Layout} {rest : Word}

theorem buildKey (which : older p) (b : base t) (op : optionPair t e z)
    (spare : fitting p (fringe m) rest) (away : ∀ c ∈ initial t e z, ∀ d ∈ rest, c ≠ d) :
    matching (paint t e z m rest) (spell t e z) ∧ fullFit (paint t e z m rest) p := by
  have fit : fitting p (bins m (decide (e=z))) (initial t e z ++ rest) :=
    assemble (initialFit which b op) spare away
  obtain ⟨readout,site⟩ := printed m t e z rest
  exact ⟨⟨available fit,readout,10,7,site⟩,supplied which fit⟩

def baseOne := "BPWAEINTR".toList
def baseTwo := "FHUAEINTR".toList

theorem special (b : base t) (op : optionPair t e z) (r : reservedPair e z) :
    flexible (spell t e z) := by
  have allocation : fitting early (fringe .original) baseOne ∧ fitting late (fringe .later) baseTwo ∧
      (∀ x ∈ reserved ++ ['L','J'], ∀ y ∈ baseOne ++ baseTwo, x ≠ y) ∧ singles ⊆ reserved := by
    decide +kernel
  obtain ⟨a,d,dis,s⟩ := allocation
  have sub : initial t e z ⊆ reserved ++ ['L','J'] := by
    intro c h
    rcases List.mem_append.mp h with hc|hc
    · exact List.mem_append_left _ (s (b.2 hc))
    rw [ite_eq_right r.1] at hc
    simp at hc
    rcases hc with rfl|rfl|rfl
    · exact List.mem_append_right _ (by simp)
    · exact List.mem_append_left _ r.2.1
    exact List.mem_append_left _ r.2.2
  exact ⟨⟨_,buildKey (.inl rfl) b op a (fun c h y g => dis c (sub h) y (List.mem_append_left _ g))⟩,
    ⟨_,buildKey (.inr rfl) b op d (fun c h y g => dis c (sub h) y (List.mem_append_right _ g))⟩⟩

end Zodiac.Runs
