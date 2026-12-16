import Zodiac.Anchors.Costs

namespace Zodiac.Anchors

open Rotation Clues Interior

def miss (k : Key Char) (c v : Char) := if k c = v then 0 else 1

theorem separation {k : Key Char} (hk : Cycling k) : k 'z' ≠ k 'M' := by
  intro h
  have good := pair_ok (p := ('z',k 'M')) (q := ('M',k 'M')) hk
    (show 'z' ∈ z13 ++ z32 by decide +kernel) (show 'M' ∈ z13 ++ z32 by decide +kernel) h rfl
  have bad : ¬ Alphabet.NoDouble ['z','M'] := by decide +kernel
  exact bad (by simpa [allowed] using good)

theorem cells (k : Key Char) :
    mismatches k pins = miss k 'z' 'N' + miss k '0' 'O' + miss k 'K' 'T' +
      miss k 'N' 'M' + miss k 'A' 'A' + miss k 'M' 'N' ∧
    mismatches k outline = mismatches k pins + miss k 'A' 'A' + miss k 'N' 'M' +
      miss k 'M' 'N' + 2*miss k '0' 'O' ∧
    mismatches k proposal = mismatches k outline + miss k 'E' 'I' + miss k '[' 'R' := by
  have p : pins = [('z','N'),('0','O'),('K','T'),('N','M'),('A','A'),('M','N')] := by
    decide +kernel
  have o : outline = [('A','A'),('N','M'),('z','N'),('0','O'),('K','T'),('0','O'),('M','N'),
    ('0','O'),('N','M'),('A','A'),('M','N')] := by decide +kernel
  have f : proposal = [('A','A'),('E','I'),('N','M'),('z','N'),('0','O'),('K','T'),('0','O'),
    ('M','N'),('0','O'),('[','R'),('N','M'),('A','A'),('M','N')] := by decide +kernel
  rw [p,o,f]
  simp only [mismatches,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,miss]
  omega

theorem lower {k : Key Char} (hk : Cycling k) {m : Mask} (hm : m ∈ options) :
    1 ≤ mismatches k pins ∧
    2 ≤ mismatches k pins + mismatches k m ∧
    1 ≤ mismatches k outline ∧
    3 ≤ mismatches k outline + mismatches k m ∧
    4 ≤ mismatches k outline + 2*mismatches k m ∧
    1 ≤ mismatches k proposal ∧
    4 ≤ mismatches k proposal + mismatches k m := by
  obtain ⟨a,b,c,d⟩ := barriers k hk _ hm
  have clash := separation hk
  obtain ⟨p,o,f⟩ := cells k
  unfold miss at p o f
  by_cases h : k 'M' = 'N'
  · have z : k 'z' ≠ 'N' := fun e => clash (e.trans h.symm)
    simp only [ite_eq_right z] at p
    specialize b h
    by_cases i : k 'A' = 'A'
    · by_cases r : k '[' = 'R'
      · specialize d i h r
        omega
      rw [ite_eq_right r] at f
      omega
    rw [ite_eq_right i] at p o
    omega
  rw [ite_eq_right h] at p o
  by_cases i : k 'A' = 'A'
  · specialize a i
    by_cases e : k 'E' = 'I'
    · specialize c i e
      omega
    rw [ite_eq_right e] at f
    omega
  rw [ite_eq_right i] at p o
  omega

end Zodiac.Anchors
