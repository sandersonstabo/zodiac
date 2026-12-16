import Zodiac.Sites.Replace
import Zodiac.Sites.Omit
import Zodiac.Sites.Check
import Zodiac.Sites.Examples

namespace Zodiac.Sites

theorem positive (op : Edit) (site : Nat) (inside : site ∈ forced op) (k : Key Char)
    (h : Required k op site) : value site ∈ "AN0M".toList.map k := by
  cases op
  · simp only [forced,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact general replaceAt0Valid k h
    · exact general replaceAt2Valid k h
    · exact general replaceAt3Valid k h
    · exact general replaceAt5Valid k h
    · exact general replaceAt6Valid k h
    · exact general replaceAt10Valid k h
    · exact necessary k .replace h
    exact general replaceAt12Valid k h
  simp only [forced,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl|rfl|rfl|rfl|rfl
  · exact general omitAt0Valid k h
  · exact general omitAt4Valid k h
  · exact general omitAt5Valid k h
  · exact necessary k .omit h
  exact general omitAt12Valid k h

theorem classification : Classification := by
  intro op i hi
  obtain ⟨k,hk,check⟩ := examples op i hi
  exact ⟨⟨k,hk⟩,positive op i,fun always => check.resolve_right (fun no => no (always k hk))⟩

end Zodiac.Sites
