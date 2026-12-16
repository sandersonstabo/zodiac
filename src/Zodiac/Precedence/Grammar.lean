import Zodiac.Precedence.Statements

namespace Zodiac.Precedence

open Numbers

def troublesome (v : Option Char) := v = some 'I' ∨ v = some 'A'

def ending (s : Letters) (j : Nat) :=
  j+1 = s.length ∧ 2 ≤ j ∧ s[j-2]? ≠ some 'S'

def simple (s : Letters) :=
  3 ≤ s.length ∧ ¬troublesome s[0]? ∧ 'A' ∉ s ∧
  ∀ j ∈ List.range s.length, s[j]? = some 'Y' → ending s j

instance (s : Letters) : Decidable (simple s) := by
  unfold simple troublesome ending
  infer_instance

theorem words : ∀ w ∈ names, simple w.toList := by decide +kernel

def guarded (s : Letters) :=
  (∀ j, s[j]? = some 'A' → j+2 < s.length ∧ s[j+2]? ≠ some 'N') ∧
  (∀ j, s[j]? = some 'Y' → troublesome s[j+1]? →
    2 ≤ j ∧ s[j-2]? ≠ some 'S' ∧ s[j+6]? = some 'S')

theorem beginUnit {u : String} (hu : u ∈ ["RADIANS","INCHES"]) :
    guarded u.toList := by
  have cert : ∀ v ∈ ["RADIANS","INCHES"], ∀ j ∈ List.range v.toList.length,
      (v.toList[j]? = some 'A' → j+2 < v.toList.length ∧ v.toList[j+2]? ≠ some 'N') ∧
      v.toList[j]? ≠ some 'Y' := by decide +kernel
  constructor
  · intro j h
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
    exact (cert u hu j (List.mem_range.mpr lt)).1 h
  intro j h
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  exact False.elim ((cert u hu j (List.mem_range.mpr lt)).2 h)

theorem unitOnly {l : List String} {u : String} (hu : u ∈ ["RADIANS","INCHES"])
    (hl : ∀ w ∈ l, w ∈ names) (h : troublesome (phrase l u)[0]?) :
    (phrase l u)[5]? = some 'S' := by
  cases l with
  | nil =>
    have cert : ∀ v ∈ ["RADIANS","INCHES"], (v.toList[0]? = some 'I' ∨ v.toList[0]? = some 'A') →
        v.toList[5]? = some 'S' := by decide +kernel
    exact cert u hu h
  | cons w t =>
    have hw := words w (hl _ (by simp))
    have len := hw.1
    simp only [phrase,numeral,List.flatMap_cons,List.append_assoc,List.getElem?_append_left
      (show 0 < w.toList.length by omega)] at h
    exact False.elim (hw.2.1 h)

theorem addWord {s t : Letters} (a : simple s) (b : guarded t)
    (step : troublesome t[0]? → t[5]? = some 'S') : guarded (s ++ t) := by
  constructor
  · intro j h
    by_cases lt : j < s.length
    · rw [List.getElem?_append_left lt] at h
      obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp h
      exact False.elim (a.2.2.1 (List.mem_iff_getElem.mpr ⟨j,hi,eq⟩))
    rw [List.getElem?_append_right (by omega)] at h
    obtain ⟨short,other⟩ := b.1 _ h
    rw [List.length_append,List.getElem?_append_right (by omega),
      show j+2-s.length = j-s.length+2 by omega]
    exact ⟨by omega,other⟩
  intro j h next
  by_cases lt : j < s.length
  · rw [List.getElem?_append_left lt] at h
    obtain ⟨last,ge,avoid⟩ := a.2.2.2 j (List.mem_range.mpr lt) h
    rw [last,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at next
    rw [List.getElem?_append_left (show j-2 < s.length by omega),
      List.getElem?_append_right (show s.length ≤ j+6 by omega),
      show j+6-s.length = 5 by omega]
    exact ⟨ge,avoid,step next⟩
  rw [List.getElem?_append_right (by omega)] at h
  rw [List.getElem?_append_right (by omega),show j+1-s.length = j-s.length+1 by omega] at next
  obtain ⟨large,avoid,last⟩ := b.2 _ h next
  rw [List.getElem?_append_right (show s.length ≤ j-2 by omega),
      List.getElem?_append_right (show s.length ≤ j+6 by omega),
      show j+6-s.length = j-s.length+6 by omega,
      show j-2-s.length = j-s.length-2 by omega]
  exact ⟨by omega,avoid,last⟩

theorem grammar {l : List String} {u : String} (hu : u ∈ ["RADIANS","INCHES"])
    (hl : ∀ w ∈ l, w ∈ names) : guarded (phrase l u) := by
  induction l with
  | nil => exact beginUnit hu
  | cons w t ih =>
    have rest : ∀ v ∈ t, v ∈ names := fun v hv => hl _ (List.mem_cons_of_mem _ hv)
    simp only [phrase,numeral,List.flatMap_cons,List.append_assoc]
    exact addWord (words w (hl _ (by simp))) (ih rest) (unitOnly hu rest)

end Zodiac.Precedence
