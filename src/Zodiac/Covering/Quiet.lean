import Zodiac.Covering.Screen

namespace Zodiac.Covering

open Rotation Catalog Clues Partial Multiplicity

def options : List (Spot × Word) :=
  [((12,19),['D']),((14,21),['R','S']),((17,11),['H']),((18,12),['C'])]

def limit (letters : Word) (a : Char) :=
  if a ∈ letters then ['['] else "EzK[".toList

def quietRule (p : Spot) (letters : Word) : Prop :=
  p ∈ basis ∧ p ∈ core ∧ Given (pins p) ∧
  (∀ x ∈ pins p, x.1 ∉ inner) ∧
  ∀ a ∈ units, accepts (bits (limit letters a ++ fiber (pins p) a)) = true

instance (p : Spot) (letters : Word) : Decidable (quietRule p letters) := by
  unfold quietRule
  infer_instance

theorem choices : ∀ q ∈ options, quietRule q.1 q.2 := by decide +kernel

theorem clearCore : ∀ p ∈ core, blank p = true := by decide +kernel

def few (k : Key Char) := [k 'E',k 'z',k 'K']

theorem escape (k : Key Char) : ∃ q ∈ options, ∀ a ∈ q.2, a ∉ few k := by
  by_cases d : 'D' ∈ few k
  · by_cases h : 'H' ∈ few k
    · by_cases c : 'C' ∈ few k
      · refine ⟨((14,21),['R','S']),by decide +kernel,?_⟩
        intro a ha bad
        have nd : [a,'D','H','C'].Nodup := by
          simp at ha
          rcases ha with rfl|rfl <;> decide +kernel
        have subset : [a,'D','H','C'] ⊆ few k := by simp [bad,d,h,c]
        have bound := nd.length_le_of_subset subset
        simp [few] at bound
      exact ⟨((18,12),['C']),by decide +kernel,by simpa using c⟩
    exact ⟨((17,11),['H']),by decide +kernel,by simpa using h⟩
  exact ⟨((12,19),['D']),by decide +kernel,by simpa using d⟩

theorem placeQuiet {k : Key Char} (h : Sound k) (avoid : Avoids k) :
    ∃ p ∈ core, p ∈ basis ∧ Works k p := by
  obtain ⟨⟨p,letters⟩,hp,fresh⟩ := escape k
  obtain ⟨main,mem,given,apart,good⟩ := choices _ hp
  refine ⟨p,mem,main,extend given h ⟨fun x hx h1 => False.elim (apart x hx h1),?_⟩⟩
  intro a ha
  obtain ⟨c,hc,inside⟩ := accepts_iff.mp (good a ha)
  refine ⟨c,hc,?_⟩
  intro i hi
  apply inside
  rcases List.mem_append.mp hi with old|fixed
  · apply List.mem_append_left
    obtain ⟨inShort,eq⟩ := group_iff.mp old
    have outside : i ∉ "AN0M".toList := fun z => avoid i z (eq.symm ▸ ha)
    have only : i ∈ ['E','z','K','['] := by
      have split : ∀ x ∈ inner, x ∈ "AN0M".toList ∨ x ∈ ['E','z','K','['] := by decide +kernel
      exact (split i inShort).resolve_left outside
    unfold limit
    split
    next chosen =>
      have none : a ∉ few k := fresh a chosen
      simp [few] at none
      simp at only ⊢
      grind
    exact only
  exact List.mem_append_right _ fixed

theorem avoidance : Avoidance := by
  intro k upper cyclesOk
  constructor
  · intro avoid
    obtain ⟨p,hp,_,ok⟩ := placeQuiet (original rfl cyclesOk upper) avoid
    exact ⟨p,hp,ok⟩
  rintro ⟨p,hp,ok⟩
  exact quiet (ready ok).2.1 (clearCore p hp)

end Zodiac.Covering
