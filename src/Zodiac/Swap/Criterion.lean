import Zodiac.Swap.Statements
import Zodiac.Symmetry.Rigidity

namespace Zodiac.Swap

open Rotation Orders Counting Symmetry

theorem oldFlip : ∀ a ∈ old, flip a ∈ old ∧ flip (flip a) = a ∧
    ∀ b ∈ old, edge (flip a) (flip b) = edge a b := by decide +kernel

theorem exchanged {k : Key Char} (h : Shared k) : Shared (k ∘ flip) ↔ ¬collision k := by
  have start := (necessary h.2)
  have legal : Solo (k ∘ flip) := by
    apply rules.mpr
    intro a ha b hb eq
    rw [← (oldFlip a ha).2.2 b hb]
    exact rules.mp start.1 _ (oldFlip _ ha).1 _ (oldFlip _ hb).1 eq
  have upper : Multiplicity.Upper (k ∘ flip) z13 :=
    fun _ ha => h.1 _ (inOld.mp (oldFlip _ (inOld.mpr ha)).1)
  have cond := start.2
  unfold Shared
  rw [extends_over (pool := Partial.alphabet) (by decide +kernel) (by decide +kernel)]
  simp only [upper,legal,true_and]
  change (k 'N' = k '[' → k 'N' ≠ k 'M' ∧ k 'N' ≠ k 'K') ↔ ¬collision k
  unfold ObeysTriples at cond
  unfold collision
  grind

theorem linked {k j : Key Char} {s : Word} (hs : same s z13)
    (eq : (s.map flip).map j = s.map k) :
    z13.map j = z13.map (k ∘ flip) := by
  rw [List.map_map,List.map_inj_left] at eq
  apply List.map_congr_left
  intro i hi
  have a := oldFlip i (inOld.mpr hi)
  have value := eq _ (hs.2 (inOld.mp a.1))
  simp only [Function.comp_apply,a.2.1] at value
  exact value

theorem of_shared {k j : Key Char} (eq : z13.map j = z13.map k) (hj : Shared j) : Shared k := by
  have same := List.map_inj_left.mp eq
  obtain ⟨g,left,cycles⟩ := hj.2
  refine ⟨?_,g,fun a ha => (left a ha).trans (same a ha),cycles⟩
  intro a ha
  rw [← same _ ha]
  exact hj.1 a ha

theorem of_units {k j : Key Char} (eq : z13.map j = z13.map k) (hj : Panel.Eligible j) :
    Panel.Eligible k := by
  obtain ⟨p,he,g,left,h⟩ := hj
  exact ⟨p,he,g,left.trans eq,h⟩

theorem swapped {k : Key Char} {s : Word} (hs : same s z13) :
    (s.map flip).map (k ∘ flip) = s.map k := by
  rw [List.map_map,List.map_inj_left]
  exact fun a ha => congrArg k (oldFlip a (inOld.mpr (hs.1 ha))).2.1

theorem criterion : Criterion := by
  intro s hs w
  constructor
  · rintro ⟨⟨k,good,rfl⟩,none⟩
    exact ⟨k,⟨good,Classical.byContradiction fun ok =>
      none ⟨_,(exchanged good).mpr ok,swapped hs⟩⟩,rfl⟩
  rintro ⟨k,⟨good,bad⟩,rfl⟩
  refine ⟨⟨k,good,rfl⟩,?_⟩
  rintro ⟨j,hj,eq⟩
  exact (exchanged good).mp (of_shared (linked hs eq) hj) bad

theorem joint {s : Word} (hs : same s z13) {k : Key Char} (h : Panel.Eligible k) :
    Lost s (s.map k) ↔ collision k := by
  constructor
  · intro loss
    apply Classical.byContradiction
    intro good
    exact loss.2 ⟨_,(exchanged (Orders.subset h)).mpr good,swapped hs⟩
  intro bad
  exact (criterion _ hs _).mpr ⟨k,⟨Orders.subset h,bad⟩,rfl⟩

end Zodiac.Swap
