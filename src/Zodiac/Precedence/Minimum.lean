import Zodiac.Precedence.Exclusion

namespace Zodiac.Precedence

def witness (c : Char) :=
  let mapping := z13.zip "AAMNOTONOIMAN".toList ++ z32.zip "ZERORADIANSBBAZEROINCHESBZABNBBE".toList
  (mapping.lookup c).getD 'B'

theorem confirm {k : Key Char} {start : Nat} {s : Letters}
    (len : start+s.length ≤ 32)
    (hit : ∀ j ∈ List.range s.length, (z32.map k)[start+j]? = s[j]?) : spelled k start s := by
  refine ⟨len,?_⟩
  intro j c eq
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp eq
  exact (hit j (List.mem_range.mpr lt)).trans eq

theorem minimum : Minimum := by
  constructor
  · exact fun _ _ _ _ _ h => lower h
  refine ⟨witness,"ZERO","ZERO",0,14,?_,by decide +kernel⟩
  exact ⟨by unfold valid; decide +kernel,by unfold valid; decide +kernel,
    confirm (by decide +kernel) (by decide +kernel),confirm (by decide +kernel) (by decide +kernel),
    by unfold apart; decide +kernel⟩

end Zodiac.Precedence
