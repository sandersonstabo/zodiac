import Zodiac.Framed.Necessary
import Zodiac.Framed.Realize

namespace Zodiac.Framed

open Rotation Clues Partial Separators Plan

theorem exceptionalStart : ExceptionalStart := by
  intro w cap late i lo hi
  constructor
  · intro fits
    have condition := necessary w late i lo hi fits
    obtain ⟨f,valid,_⟩ := fits
    exact ⟨base valid,condition⟩
  · rintro ⟨ok,h⟩
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact carried (t := lastC) cap ok h
    · exact carried (t := lastH) cap ok h
    · exact carried (t := lastE) cap ok h

variable {w : Reading}

theorem earliestIff (cap : inputs w ⊆ alphabet) : FitsAt w 1 14 ↔ Base w ∧ Early w := by
  constructor
  · intro fits
    by_cases early : Early w
    · obtain ⟨f,valid,_⟩ := fits
      exact ⟨base valid,early⟩
    · have ex := necessary w early 14 (by decide) (by decide) fits
      simp [Exception] at ex
  · exact fun h => carried (t := earliest) cap h.1 h.2

theorem one (cap : inputs w ⊆ alphabet) : Possible w 1 ↔ Base w ∧ Quick w := by
  constructor
  · rintro ⟨i,lo,hi,hit⟩
    by_cases early : Early w
    · obtain ⟨f,valid,_⟩ := hit
      exact ⟨base valid,Or.inl early⟩
    · obtain ⟨ok,exception⟩ := (exceptionalStart w cap early i lo hi).mp hit
      exact ⟨ok,by unfold Quick Exception at *; grind⟩
  · rintro ⟨ok,h⟩
    rcases h with a | c | h | e
    · exact ⟨14,by decide,by decide,carried (t := earliest) cap ok a⟩
    · exact ⟨26,by decide,by decide,carried (t := lastC) cap ok c⟩
    · exact ⟨25,by decide,by decide,carried (t := lastH) cap ok h⟩
    · exact ⟨24,by decide,by decide,carried (t := lastE) cap ok e⟩

theorem two (cap : inputs w ⊆ alphabet) : Possible w 2 ↔ Base w := by
  constructor
  · rintro ⟨i,_,_,f,valid,_⟩
    exact base valid
  · intro ok
    refine ⟨14,by decide,by decide,?_⟩
    by_cases early : Early w
    · obtain ⟨f,valid,h⟩ := (earliestIff cap).mpr ⟨ok,early⟩
      exact ⟨f,valid,Nat.le_trans h (by decide)⟩
    · have late : w.n ∈ ['C','H','E'] := Classical.byContradiction early
      simp only [List.mem_cons,List.not_mem_nil,or_false] at late
      rcases late with c | h | e
      · exact carried (t := skipC) cap ok c
      · exact carried (t := skipH) cap ok h
      · exact carried (t := skipE) cap ok e

theorem classification : Classification := by
  intro w cap
  refine ⟨?_,two cap,one cap,earliestIff cap,?_⟩
  · constructor
    · rintro ⟨f,valid⟩
      exact base valid
    · intro ok
      obtain ⟨i,_,_,f,valid,_⟩ := (two cap).mpr ok
      exact ⟨f,valid⟩
  · rintro ⟨i,lo,hi,f,valid,zero⟩
    have bad := Separators.lower f valid.1 valid.2.2.2.1 i lo hi
    omega

end Zodiac.Framed
