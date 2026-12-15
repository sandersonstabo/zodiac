import Zodiac.Misprint.Common
import Zodiac.Misprint.Vocabulary

namespace Zodiac.Misprint

theorem forwardOfYou {p : Placement} {f : Copy} {k : Key Char}
    (hp : layout p) (h : Realized p f k) (u : You f k) :
    p = (15,23) ∨ p = (16,23) := by
  have ok := necessary h.1 hp h.2
  have mem : p ∈ survivors := List.mem_filter.mpr ⟨includes hp,decide_eq_true ok⟩
  have reject : ∀ q ∈ survivors, q.2 ≠ 23 →
      resolve q 19 = some 'E' ∨ resolve q 19 = some 'H' ∨ resolve q 19 = some 'C' := by
    decide +kernel
  by_cases forward : p.2 = 23
  · unfold possible at ok
    have num : p.1 = 15 ∨ p.1 = 16 := by omega
    rcases num with n|n
    · exact .inl (Prod.ext n forward)
    · exact .inr (Prod.ext n forward)
  obtain a|b|c := reject p mem forward
  · exact False.elim ((show 'Y' ≠ 'E' by decide) (u.1.symm.trans (predicted hp h 19 (by decide) _ a)))
  · exact False.elim ((show 'Y' ≠ 'H' by decide) (u.1.symm.trans (predicted hp h 19 (by decide) _ b)))
  · exact False.elim ((show 'Y' ≠ 'C' by decide) (u.1.symm.trans (predicted hp h 19 (by decide) _ c)))

def phraseKey (p : Placement) : Key Char
  | 'O' => 'Y'
  | 'k' => 'O'
  | 'f' => 'D'
  | c => firstKey p c

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem continuation : Continuation := by
  constructor
  · intro p hp f k h u
    have which := forwardOfYou hp h u
    have num : p.2 = 23 := by rcases which with rfl|rfl <;> rfl
    have also : f 27 = f 19 := by
      rw [intact hp h 27 (by decide) (by omega),intact hp h 19 (by decide) (by omega)]
      decide
    refine ⟨which, predicted hp h 14 (by decide) _ ?_, (congrArg k also).trans u.1,
      predicted hp h 22 (by decide) _ ?_, predicted hp h 23 (by decide) _ ?_,
      predicted hp h 42 (by decide) _ ?_⟩
    all_goals rcases which with rfl|rfl <;> decide +kernel
  · intro r hr
    have check : ∀ q ∈ [15,16], test (q,23) (alpha (q,23)) (phraseKey (q,23)) [1,3,8,40] = true :=
      by decide +kernel
    obtain ⟨ok,inside,perm⟩ := correct (check r hr)
    refine ⟨alpha (r,23), phraseKey (r,23), ⟨ok,perm.length_eq⟩,inside,?_⟩
    simp at hr
    rcases hr with rfl|rfl <;> unfold You <;> decide +kernel

end Zodiac.Misprint
