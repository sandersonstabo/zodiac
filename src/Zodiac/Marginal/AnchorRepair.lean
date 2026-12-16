import Zodiac.Marginal.Simple
import Zodiac.Marginal.Cue

namespace Zodiac.Marginal

open Rotation

theorem onlyOne : OnlyOne := by
  intro v hv
  constructor
  · intro eq
    have bad := hv 'z' (by decide +kernel) 'M' (by decide +kernel) eq
    contradiction
  · intro eq
    have bad := hv 'E' (by decide +kernel) '[' (by decide +kernel) eq
    contradiction

theorem rejectAnchors : RejectAnchors := by
  intro k h pair
  change [k 'z',k '0',k 'K'] = ['N','O','T'] ∧ [k 'N',k 'A',k 'M'] = ['M','A','N'] at pair
  simp only [List.cons.injEq] at pair
  have hit : k 'z' = 'N' := pair.1.1
  have other : k 'M' = 'N' := pair.2.2.2.1
  have bad := h 'z' (by decide +kernel) 'M' (by decide +kernel) (hit.trans other.symm)
  contradiction

theorem repairSites : RepairSites := by
  intro v hv cost
  have diff := (onlyOne v hv).1
  unfold blockCost mismatch at *
  grind

theorem simpleKey (a b c d e f g h : Char)
    (nd : [e,g,d,a,b,c,f,h].Nodup) :
    SimpleOn z13 (PairChoice.key ⟨⟨a,b,c⟩,⟨d,e,f⟩,g,h⟩) := by
  intro x hx y hy xy
  have check : ∀ z ∈ z13, z ∈ "AENz0KM[".toList := by decide +kernel
  have sx := check x hx
  have sy := check y hy
  change x ∈ ['A','E','N','z','0','K','M','['] at sx
  change y ∈ ['A','E','N','z','0','K','M','['] at sy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at sx sy
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at nd
  rcases sx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases sy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [PairChoice.key] at xy <;> grind

theorem completeRepair : CompleteRepair := by
  intro ch safe
  have uniq : ch ≠ 'N' ∧ ch ≠ 'M' ∧ ch ≠ 'A' ∧ ch ≠ 'O' ∧ ch ≠ 'T' := by
    change ch ∉ ['N','O','M','A','T'] at safe
    simp only [List.mem_cons,List.not_mem_nil] at safe
    grind
  obtain ⟨e,h,distinct⟩ : ∃ e h : Char,
      ['A',e,'M',ch,'O','T','N',h].Nodup ∧ ['A',e,'M','N','O','T',ch,h].Nodup := by
    by_cases a : ch = 'I'
    · subst ch
      exact ⟨'R','S',by decide +kernel⟩
    by_cases b : ch = 'R'
    · subst ch
      exact ⟨'I','S',by decide +kernel⟩
    refine ⟨'I','R',?_⟩
    simp [List.nodup_cons] <;> grind
  exact ⟨⟨⟨ch,'O','T'⟩,⟨'M','A','N'⟩,e,h⟩,⟨⟨'N','O','T'⟩,⟨'M','A',ch⟩,e,h⟩,
    simpleKey _ _ _ _ _ _ _ _ distinct.1,simpleKey _ _ _ _ _ _ _ _ distinct.2,
    rfl,rfl,rfl,rfl,by simp [blockCost,mismatch,uniq.1],by simp [blockCost,mismatch,uniq.1]⟩

end Zodiac.Marginal
