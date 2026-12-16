import Zodiac.Anchors.Later

namespace Zodiac.Anchors

open Rotation Clues Interior Partial Counting

def exceptZ := outline.erase ('z','N') ++ [('[','I')]

theorem missing {k : Key Char} (hk : Cycling k) (small : mismatches k outline ≤ 1)
    {m : Mask} (hm : m ∈ options) (large : mismatches k m ≤ 2) :
    Matches k exceptZ := by
  have eq : k 'M' = 'N' := by
    obtain ⟨p,q,_⟩ := cells k
    by_cases b : k 'M' = 'N'
    · exact b
    unfold miss at p q
    rw [ite_eq_right b] at p q
    omega
  have ne : k 'z' ≠ 'N' := fun u => separation hk (u.trans eq.symm)
  have old := only (p := ('z','N')) outline (by decide +kernel) ne small
  have a : k 'A' = 'A' := old ('A','A') (by decide +kernel)
  have yes := (windows.1 k hk a eq m hm large).2.2
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact old q h
  rw [List.mem_singleton.mp h]
  exact yes

theorem excludes {k : Key Char} (hk : Cycling k) (known : Matches k exceptZ) (s : Char)
    (off : s ∈ z13) (alphabetic : k s ∈ alphabet) (xs : Word)
    (out : ∀ x ∈ alphabet, x ∈ xs ∨ ∃ p ∈ exceptZ, ¬ allowed p (s,x)) :
    k s ∈ xs := by
  rcases out _ alphabetic with h | ⟨p,hp,no⟩
  · exact h
  have seen : Inside exceptZ := by decide +kernel
  exact (no (pair_ok hk (seen p hp) (List.mem_append_left _ off) (known _ hp) rfl)).elim

theorem shown {k : Key Char} (known : Matches k exceptZ) :
    z13.map k = alternative (k 'E') (k 'z') := by
  have a : k 'A' = 'A' := known ('A','A') (by decide +kernel)
  have n : k 'N' = 'M' := known ('N','M') (by decide +kernel)
  have o : k '0' = 'O' := known ('0','O') (by decide +kernel)
  have t : k 'K' = 'T' := known ('K','T') (by decide +kernel)
  have m : k 'M' = 'N' := known ('M','N') (by decide +kernel)
  have r : k '[' = 'I' := known ('[','I') (by decide +kernel)
  have printed : z13 = ['A','E','N','z','0','K','0','M','0','[','N','A','M'] := by decide +kernel
  rw [printed]
  simp only [List.map_cons,List.map_nil,a,n,o,t,m,r]
  rfl

theorem possibleE {k : Key Char} (hk : Cycling k) (known : Matches k exceptZ)
    (hx : k 'E' ∈ alphabet) : k 'E' ∈ second :=
  excludes hk known 'E' (by decide +kernel) hx second (by decide +kernel)

end Zodiac.Anchors
