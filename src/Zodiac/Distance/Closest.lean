import Zodiac.Distance.Sizes
import Zodiac.Swap.Units

namespace Zodiac.Distance

open Rotation Orders Counting Symmetry

theorem separate : Separate := by
  intro s t hs ht ne other
  rcases failures hs ht ne other with forward|reverse
  · exact many hs ht forward
  have lost := many ht hs reverse
  have a := population s hs
  have b := population t ht
  exact ⟨opposite a.1 b.1 lost.1,opposite a.2.1 b.2.1 lost.2⟩

theorem closest : Closest := by
  intro s t hs ht ne
  by_cases eq : s.map flip = t
  · subst t
    have a := Swap.count s hs
    have b := (Swap.units s hs).1
    exact ⟨⟨of_size a (Nat.le_refl _) fun _ h => h,of_size b (Nat.le_refl _) fun _ h => h⟩,
      ⟨fun _ => rfl,fun _ => a⟩,⟨fun _ => rfl,fun _ => b⟩⟩
  have bound := separate s t hs ht ne eq
  refine ⟨⟨monotone (by decide) bound.1,monotone (by decide) bound.2⟩,?_,?_⟩
  · exact ⟨fun h => False.elim (by have := compare h bound.1; omega),fun h => False.elim (eq h)⟩
  exact ⟨fun h => False.elim (by have := compare h bound.2; omega),fun h => False.elim (eq h)⟩

end Zodiac.Distance
