import Zodiac.Panel.Overlap

namespace Zodiac.Panel

open Rotation Covering Counting

theorem text_iff (w : Word) :
    Draw z13 Eligible w ↔ ∃ r ∈ table, Text r.2 w := by
  constructor
  · rintro ⟨k,h,rfl⟩
    obtain ⟨valid,r,member,ok⟩ := (filtering _).mp h
    exact ⟨r,member,k,⟨valid,ok⟩,rfl⟩
  rintro ⟨r,member,k,⟨valid,ok⟩,rfl⟩
  exact ⟨k,(filtering _).mpr ⟨valid,r,member,ok⟩,rfl⟩

theorem count : Count := by
  have both := major.union minor (by rintro _ h ⟨_,_,_,no⟩; exact no h)
  rw [amounts.1,amounts.2] at both
  apply both.transport
  intro w
  rw [text_iff]
  simp only [Central,Remaining,table,List.mem_append]
  grind

def first := centers[0]

theorem firstRow : first ∈ table ∧ first.1 = (0,0) := by decide +kernel

theorem coreCount : CoreCount := by
  have size := measure firstRow.1
  have howMany : volume first.2 = 21589303680 := by decide +kernel
  rw [howMany] at size
  apply size.transport
  intro w
  constructor
  · rintro ⟨k,⟨valid,h⟩,rfl⟩
    have avoid := (avoiding firstRow.1 firstRow.2 (inside firstRow.1 h).1).mp h
    exact ⟨k,⟨(filtering _).mpr ⟨valid,first,firstRow.1,h⟩,avoid⟩,rfl⟩
  rintro ⟨k,⟨poss,avoid⟩,rfl⟩
  obtain ⟨valid,r,m,h⟩ := (filtering k).mp poss
  exact ⟨k,⟨valid,(avoiding firstRow.1 firstRow.2 (inside m h).1).mpr avoid⟩,rfl⟩

end Zodiac.Panel
