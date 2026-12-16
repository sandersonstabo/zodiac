import Zodiac.Anchors.Attain
import Zodiac.Anchors.Choice

namespace Zodiac.Anchors

open Rotation Clues Interior

def pair : Mask := [('A','A'),('z','N')]

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem placement : ∀ m ∈ options, m = first ∨ check 2 pair m = true := by
  decide +kernel

theorem only {k : Key Char} {p : Mark} (m : Mask) (h : p ∈ m) (bad : k p.1 ≠ p.2)
    (cost : mismatches k m ≤ 1) : Matches k (m.erase p) := by
  have pass (n : Mask) (eq : mismatches k n = 0) : Matches k n := by
    intro p hp
    induction n with
    | nil => simp at hp
    | cons q qs ih =>
      simp [mismatches] at eq
      rcases List.mem_cons.mp hp with same | inTail
      · simpa [same] using eq.1
      exact ih eq.2 inTail
  rw [Clues.reordered k (List.perm_cons_erase h)] at cost
  change (if k p.1 = p.2 then 0 else 1) + mismatches k _ ≤ 1 at cost
  rw [ite_eq_right bad] at cost
  exact pass _ (by omega)

theorem pairForcesWindow : PairForcesWindow := by
  intro k valid ha hz m hm limit
  have unique : m = first := by
    rcases placement _ hm with eq | fail
    · exact eq
    have no := sound valid (by simp [pair,Matches,ha,hz]) (by decide +kernel) _ hm fail
    omega
  subst m
  have bad : k '8' ≠ 'A' := by
    intro equal
    exact (by decide +kernel : ¬ allowed ('8','A') ('A','A'))
      (pair_ok valid (by decide +kernel) (by decide +kernel) equal ha)
  exact ⟨rfl,only (p := lost) _ (by decide +kernel) bad limit,bad⟩

end Zodiac.Anchors
