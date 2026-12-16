import Zodiac.Prefix.Letters

namespace Zodiac.Prefix

open Turns Clues Precedence

theorem opening {w : Schedule} {a b : List String} {r i : Nat}
    (h : anchored w a b r i) (l : both skips w ≤ 4) : starts a r := by
  obtain ⟨p,_,other,left,_,low,high⟩ := early h l
  have eq : r+(numeral a).length+1 = 5 := by omega
  rw [point,eq] at p
  have bad := noLetters p low high l other
  have clean : ∀ c ∈ numeral a, c ≠ 'O' ∧ c ≠ 'N' := by
    intro c hc
    obtain ⟨j,jc⟩ := List.mem_iff_getElem?.mp hc
    have small := (List.getElem?_eq_some_iff.mp jc).choose
    have key := (Typos.parts h.2.2.2.2.1).1.2 _ _ jc
    rw [List.getElem?_map] at key
    obtain ⟨q,mem,hit⟩ := Option.map_eq_some_iff.mp key
    have sub : q ∈ z32.take 4 :=
      List.mem_iff_getElem?.mpr ⟨_,(List.getElem?_take_of_lt (by omega)).trans mem⟩
    exact hit ▸ bad q sub
  obtain ⟨u,hu,rfl⟩ := one h.2.2.1 (by omega)
  have select : ∀ s ∈ Numbers.names, (numeral [s]).length ≤ 4 →
      (∀ c ∈ numeral [s], c ≠ 'O' ∧ c ≠ 'N') → s = "FIVE" ∨ s = "SIX" := by decide +kernel
  rcases select u hu (by omega) clean with rfl|rfl
  · change r+4 = 4 at left
    exact Or.inl ⟨rfl,by omega⟩
  change r+3 = 4 at left
  exact Or.inr ⟨rfl,by omega⟩

theorem previous {w : Schedule} {a b : List String} {r i : Nat}
    (h : anchored w a b r i) (l : both skips w ≤ 4) :
    ∃ c ∈ z32.take 7, w.key c = 'I' := by
  have p := (Typos.parts h.2.2.2.2.1).1
  rcases opening h l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨'9',by decide +kernel,Option.some.inj (p.2 1 'I' rfl)⟩
  exact ⟨'J',by decide +kernel,Option.some.inj (p.2 1 'I' rfl)⟩

end Zodiac.Prefix
