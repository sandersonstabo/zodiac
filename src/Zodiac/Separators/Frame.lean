import Zodiac.Separators.Private
import Zodiac.Clues.Witness

namespace Zodiac.Separators

open Rotation Clues

set_option maxRecDepth 10000
set_option maxHeartbeats 7000000

theorem fixedLetters {k : Key Char} (h : Matches k frame) :
    k 'A' = 'D' ∧ k 'M' = 'I' ∧ k '[' = 'A' :=
  ⟨h ('A','D') (by decide +kernel),h ('M','I') (by decide +kernel),h ('[','A') (by decide +kernel)⟩

theorem pattern : Pattern := by
  intro k h
  obtain ⟨d,i,a⟩ := fixedLetters h
  refine ⟨k 'E',k 'N',k 'z',k 'K',?_⟩
  rw [ten]
  simp only [List.map_cons,List.map_nil,d,i,a]

def starts := (List.range 13).map (· + 14)

theorem member {i : Nat} (lo : 14 ≤ i) (hi : i ≤ 26) : i ∈ starts := by
  exact List.mem_map.mpr ⟨i-14,List.mem_range.mpr (by omega),by omega⟩

theorem rejects : ∀ i ∈ starts,
    (z32.getD i ' ') ∈ z13 ++ z32 ∧ ¬allowed ('M','I') (z32.getD i ' ','I') ∧
    tail i = (z32.getD i ' ','I') :: (tail i).tail := by decide +kernel

theorem missingI : MissingI := by
  intro k good h i lo hi hi'
  obtain ⟨known,no,_⟩ := rejects i (member lo hi)
  exact no (pair_ok good (by decide +kernel) known (fixedLetters h).2.1 hi')

theorem lower (k : Key Char) (good : Cycling k) (h : Matches k frame)
    (i : Nat) (lo : 14 ≤ i) (hi : i ≤ 26) : 1 ≤ mismatches k (tail i) := by
  rw [(rejects i (member lo hi)).2.2]
  simp only [mismatches,List.map_cons,List.sum_cons,ite_eq_right (missingI k good h i lo hi)]
  exact Nat.le_add_right 1 _

end Zodiac.Separators
