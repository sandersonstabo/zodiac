import Zodiac.Terms.Upper

namespace Zodiac.Terms

open Rotation Runs Counting Window Inverse
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}

theorem repeated : Repeated := by
  intro pad extend x y r t s non left right
  have cases := upper s non left right
  have loc : ∀ d ∈ nine, d.2 = 3 ∨ d.2 = 11 := by decide +kernel
  have options : t = 3 ∨ t = 11 := loc _ cases
  obtain ⟨k,h,rfl,p,q⟩ := s
  have len := (markOrder k).1
  have c : k 'O' = 'C' := by
    rcases options with rfl|rfl
    · exact relative (j := 2) right len (by decide +kernel)
    exact relative (j := 2) right len (by decide +kernel)
  refine ⟨c,c,?_,?_⟩
  · rintro rfl
    rw [← h.2.2.2]
    exact ⟨relative (j := 5) right len (by decide +kernel),
      relative (j := 4) right len (by decide +kernel)⟩
  rintro rfl
  rw [← h.2.2.2]
  change k 'A' = 'S'
  rw [← (Inverse.starts h).1]
  exact relative (j := 6) left len (by decide +kernel)

theorem sinceOnly : Since := by
  rintro pad x y s pos
  obtain ⟨k,h,rfl,p,q⟩ := s
  have len := (markOrder k).1
  have i : k 'E' = 'I' := relative (j := 0) pos len (by decide +kernel)
  have n : k 'L' = 'N' := relative (j := 1) pos len (by decide +kernel)
  have c : k 'z' = 'C' := relative (j := 2) pos len (by decide +kernel)
  have e : k 'P' = 'E' := relative (j := 3) pos len (by decide +kernel)
  have s : k '9' = 'S' := relative (j := 5) pos len (by decide +kernel)
  obtain ⟨a,l,p,_⟩ := Inverse.starts h
  rw [← h.2.2.2]
  change [k 'A',k 'E',k 'N',k 'z',k '0'] = ['S','I','N','C','E'] ↔ [k 'C',k '9'] = ['S','S']
  simp [a,i,← l,n,c,← p,e,s]

end Zodiac.Terms
