import Zodiac.Amend.Spare

namespace Zodiac.Amend

open Rotation Runs Counting Window Inverse Terms Projection
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 58000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

theorem useful (h : replaceAt pad extend side i x) (no : ¬ admits pad extend true x) :
    adds pad extend side i := by
  obtain ⟨len,c,ok,diff,yes⟩ := h
  exact ⟨len,x,c,ok,diff,yes,no⟩

theorem possibleKey (h : nearby pad extend x) : ∃ k : Key Char, z13.map k = x := by
  have any : ∃ y, simultaneous pad extend x y := by
    rcases h with ⟨y,_,s,_⟩|⟨_,_,_,_,_,_,y,_,_,s,_⟩ <;> exact ⟨y,s⟩
  obtain ⟨_,k,w,_⟩ := any
  exact ⟨_,w.2.2.2⟩

theorem threeSuffice : ThreeSuffice := by
  intro pad extend x
  constructor
  · intro h
    obtain ⟨k,rfl⟩ := possibleKey h
    by_cases exactMatch : admits pad extend true (z13.map k)
    · obtain ⟨valid,v,_⟩ := exactIff.mp exactMatch
      exact .inl ((singleD ..).mpr ⟨valid,v⟩)
    obtain ⟨side,i,hit⟩ := h.resolve_left exactMatch
    have only := onlyFour (useful hit exactMatch)
    cases side
    · change i = 1 ∨ i = 2 ∨ i = 3 at only
      rcases only with rfl|rfl|rfl
      · exact .inr (.inl (nIncluded hit exactMatch))
      · exact .inr (.inl hit)
      exact .inr (.inr hit)
    change i = 2 at only
    subst i
    exact .inl hit
  rintro (h|h|h)
  · exact .inr ⟨true,2,h⟩
  · exact .inr ⟨false,2,h⟩
  exact .inr ⟨false,3,h⟩

end Zodiac.Amend
