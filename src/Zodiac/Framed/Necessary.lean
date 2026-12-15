import Zodiac.Framed.Basic

namespace Zodiac.Framed

open Rotation Clues Partial Separators Alphabet

set_option maxRecDepth 9000
set_option maxHeartbeats 6000000

theorem positions : ∀ i ∈ starts, ∀ a ∈ "CHE".toList, viable (tail i).tail 'N' a →
    ('z',a) ∈ (tail i).tail ∧ ((i = 26 ∧ a = 'C') ∨ (i = 25 ∧ a = 'H') ∨ (i = 24 ∧ a = 'E')) := by
  decide +kernel

theorem clashNext : ∀ a ∈ "NHE".toList, ∃ c, (c,a) ∈ (tail 26).tail ∧ ¬ValidEdges ['E','K',c] := by
  intro a ha
  have all : ∀ a ∈ "NHE".toList, ∃ c ∈ z32, (c,a) ∈ (tail 26).tail ∧ ¬ValidEdges ['E','K',c] := by
    decide +kernel
  obtain ⟨c,_,good⟩ := all a ha
  exact ⟨c,good⟩

theorem necessary (w : Reading) (late : ¬Early w) (i : Nat) (lo : 14 ≤ i) (hi : i ≤ 26)
    (fits : FitsAt w 1 i) : Exception w i := by
  obtain ⟨f,valid,near⟩ := fits
  obtain ⟨he,hn,hz,hk⟩ := reads valid
  have right := suffix lo hi valid near
  have inside : ∀ j ∈ starts, Inside (tail j).tail := by decide +kernel
  have ok := letter_ok valid.1 right (inside i (member lo hi)) (c := 'N') (by decide +kernel)
  rw [hn] at ok
  have seen : w.n ∈ "CHE".toList := by unfold Early at late; exact Classical.byContradiction late
  obtain ⟨z,place⟩ := positions i (member lo hi) w.n seen ok
  have matched : w.z = w.n := hz.symm.trans (right _ z)
  rcases place with ⟨rfl,hc⟩ | ⟨rfl,hh⟩ | ⟨rfl,hd⟩
  · refine Or.inl ⟨rfl,hc,matched.trans hc,?_,?_⟩
    · have fixed : f '9' = 'S' := right ('9','S') (by decide +kernel)
      rw [← hk,← fixed]
      exact clash valid.1 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro eq same
      obtain ⟨c,known,conflict⟩ := clashNext _ eq
      apply conflict
      have forced : f c = w.e := right (c,w.e) known
      apply valid_edges valid.1 w.e
      simp [he,hk,forced,same]
  · have fixed : f 'E' = 'N' := right ('E','N') (by decide +kernel)
    exact Or.inr (Or.inl ⟨rfl,hh,matched.trans hh,he.symm.trans fixed⟩)
  · have fixed : f 'E' = 'C' := right ('E','C') (by decide +kernel)
    have fixed' : f 'C' = 'N' := right ('C','N') (by decide +kernel)
    refine Or.inr (Or.inr ⟨rfl,hd,matched.trans hd,he.symm.trans fixed,?_⟩)
    rw [← hk,← fixed']
    exact clash valid.1 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Zodiac.Framed
