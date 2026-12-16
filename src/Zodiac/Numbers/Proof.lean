import Zodiac.Numbers.Lower

namespace Zodiac.Numbers

open Free

theorem first : First := by
  intro k r h a ha le
  have key := (rule k r).mp h
  obtain ⟨ok,least,only⟩ := small r key.1 a ha le
  have cost := bound key _ ok
  refine ⟨Nat.le_trans least cost,fun one => ?_⟩
  obtain rfl := only (Nat.le_trans cost one)
  have ko : k 'O' = 'S' := key.2.2.1 _ (fixedOS r key.1).1
  refine ⟨rfl,?_⟩
  change mismatches k [('J','T'),('|','W'),('#','E'),('O','N'),('k','T'),('[','Y')] ≤ 1 at one
  simp [mismatches,ko] at one
  change [k 'J',k '|',k '#',k 'O',k 'k',k '['] = ['T','W','E','S','T','Y']
  simp only [ko,List.cons.injEq]
  clear h key ha le ok least cost
  grind

theorem second : Second := by
  intro k r h b hb le z
  have key := (rule k r).mp h
  obtain ⟨ok,only⟩ := middle r key.1 b hb le
  exact only (Nat.eq_zero_of_le_zero (Nat.le_trans (bound key _ ok) (Nat.le_of_eq z)))

def exampleKey (c : Char) : Char :=
  match c with
  | 'A' | 'j' => 'I'
  | 'E' | 'D' | '%' => 'A'
  | 'N' => 'M'
  | 'z' | 'M' | 'H' => 'N'
  | '0' => 'O'
  | 'K' | 'J' | 'k' | 'R' => 'T'
  | '[' => 'Y'
  | 'C' | 'O' => 'S'
  | '9' => 'Q'
  | '|' => 'W'
  | '#' | '?' | 'X' | '6' => 'E'
  | 'f' => 'C'
  | '8' | 'T' => 'H'
  | 'G' | 'F' => 'R'
  | 'V' => 'D'
  | _ => 'B'

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem existsKey : realizes exampleKey 20 := by
  apply (rule _ _).mpr
  unfold conforms Multiplicity.Upper Clues.Matches reserve
  decide +kernel

theorem minimum : Minimum := by
  refine ⟨?_,?_⟩
  · intro k r a b h hp
    exact Nat.le_trans (first k r h a hp.2.1 hp.2.2.2.1).1 (Nat.le_add_right _ _)
  rintro r a b ⟨_,ha,hb,la,lb⟩
  constructor
  · rintro ⟨k,h,cost⟩
    obtain ⟨le,eq⟩ := first k r h a ha la
    unfold changes at cost
    obtain ⟨hr,hw⟩ := second k r h b hb lb (by omega)
    exact ⟨hr,(eq (by omega)).1,hw⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact ⟨exampleKey,existsKey,by decide +kernel⟩

end Zodiac.Numbers
