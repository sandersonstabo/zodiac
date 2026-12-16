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

theorem coreOption {k : Key Char} (good : Sound k) (avoid : Avoids k) {p f}
    (hp : (p,f) ∈ options) (free : ∀ a ∈ f, a ∉ few k) : Works k p := by
  obtain ⟨_,_,given,apart,inside⟩ := choices _ hp
  refine extend given good ⟨fun t ht h => False.elim (apart t ht h),?_⟩
  intro a ha
  obtain ⟨c,hc,sub⟩ := accepts_iff.mp (inside a ha)
  refine ⟨c,hc,?_⟩
  intro i hi
  apply sub
  rcases List.mem_append.mp hi with old|fixed
  · apply List.mem_append_left
    obtain ⟨mem,eq⟩ := group_iff.mp old
    have out : i ∉ "AN0M".toList := fun e => avoid _ e (eq.symm ▸ ha)
    have split : ∀ x ∈ inner, x ∉ "AN0M".toList → x ∈ ['E','z','K','['] := by decide +kernel
    have v := split _ mem out
    unfold limit
    split
    next chosen =>
      have none := free a chosen
      simp [few] at none
      simp at v ⊢
      grind
    exact v
  exact List.mem_append_right _ fixed

theorem placeQuiet {k : Key Char} (h : Sound k) (avoid : Avoids k) :
    ∃ p ∈ core, p ∈ basis ∧ Works k p := by
  obtain ⟨⟨p,letters⟩,hp,fresh⟩ := escape k
  obtain ⟨main,mem,_⟩ := choices _ hp
  exact ⟨p,mem,main,coreOption h avoid hp fresh⟩

theorem avoidance : Avoidance := by
  intro k upper cyclesOk
  constructor
  · intro avoid
    obtain ⟨p,hp,_,ok⟩ := placeQuiet (original rfl cyclesOk upper) avoid
    exact ⟨p,hp,ok⟩
  rintro ⟨p,hp,ok⟩
  exact quiet (ready ok).2.1 (clearCore p hp)

end Zodiac.Covering
