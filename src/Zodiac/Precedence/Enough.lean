import Zodiac.Precedence.Room

namespace Zodiac.Precedence

open Numbers Pruning Rotation Turns

theorem two {r i n m : Nat} (n₁ : 10 ≤ n) (n₂ : 9 ≤ m) (p : r+n ≤ 32) (q : i+m ≤ 32)
    (sep : apart r i n m) :
    ∃ c ∈ ['E','['], ∃ d ∈ ['A','M','z'],
      (c ∈ piece r n ∨ c ∈ piece i m) ∧ (d ∈ piece r n ∨ d ∈ piece i m) := by
  have get {j : Nat} {c : Char} (atCell : z32[j]? = some c) (yes : hits r i n m j) :
      c ∈ piece r n ∨ c ∈ piece i m :=
    yes.imp (readPiece atCell) (readPiece atCell)
  obtain ⟨a,b⟩ := geometry r i n m n₁ n₂ p q sep
  have first : ∃ c ∈ ['E','['], c ∈ piece r n ∨ c ∈ piece i m := by
    rcases a with h|h
    · exact ⟨'[',by simp,get rfl h⟩
    exact ⟨'E',by simp,get rfl h⟩
  obtain ⟨c,hc,inside⟩ := first
  refine ⟨c,hc,?_⟩
  rcases b with h|h|h
  · exact ⟨'A',by simp,inside,get rfl h⟩
  · exact ⟨'M',by simp,inside,get rfl h⟩
  exact ⟨'z',by simp,inside,get rfl h⟩

theorem enough : Enough := by
  intro back a ha b hb r i w p q s left right sep hs
  have lengths : ∀ t : Bool, ∀ u ∈ names,
      10 ≤ (numeralUnit t u "RADIANS").length ∧ 9 ≤ (numeralUnit t u "INCHES").length :=
    by decide +kernel
  obtain ⟨c,hc,d,hd,one,twoSigns⟩ := two (lengths back a ha).1 (lengths back b hb).2 left.1 right.1 sep
  obtain ⟨six,short⟩ := leftover c hc d hd
  have sixteen : (p++q).eraseDups.length ≤ 16 := supply back a ha b hb
  let ban := (small c d).map w.key ++ (p++q).eraseDups
  have bound : ban.length ≤ 22 := by
    simp only [ban,List.length_append,List.length_map,six]
    omega
  apply completeFresh hs
  apply chooseAvoiding bound
  have sees {x : Char} (seen : x ∈ piece r p.length ∨ x ∈ piece i q.length) : w.key x ∈ ban := by
    apply List.mem_append_right
    rw [List.mem_eraseDups,← readText left,← readText right]
    exact List.mem_append.mpr (seen.imp (List.mem_map_of_mem) (List.mem_map_of_mem))
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · rcases List.mem_append.mp h with h|h
    · rcases short x h with keep|eq|eq
      · exact List.mem_append_left _ (List.mem_map_of_mem keep)
      · exact sees (eq.symm ▸ one)
      exact sees (eq.symm ▸ twoSigns)
    exact sees (.inl h)
  exact sees (.inr h)

end Zodiac.Precedence
