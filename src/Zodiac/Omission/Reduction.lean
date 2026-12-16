import Zodiac.Omission.Suffix

namespace Zodiac.Omission

open Rotation Runs Counting Window Inverse Terms Projection Amend
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 38000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

theorem alterLeft (h : possible pad extend x u distance) : nearby pad extend x := by
  obtain ⟨y,r,t,s,_,p,_⟩ := h
  obtain ⟨k,rule,rfl⟩ := (criterion pad extend false x).mp ⟨y,t,s,p,by simp⟩
  have a : k 'A' ∈ long := rule.2.1 (by exact .head _)
  exact (fullRule _ _ _).mpr ⟨⟨rule.1,a⟩,.inl ⟨rule.2.2.1,rule.2.2.2.1⟩⟩

theorem insideOnly (s : simultaneous pad extend (z13.map k) y) (a : position y angle r)
    (no : ¬ nearby pad extend (z13.map k)) (p : position y lessC t)
    (row : (t = 14 ∧ r = 19) ∨ t = 21) : mid k := by
  have nh : 'H' ∉ signs.map k := by
    intro hit
    have m := sharedLetter s p hit (.inr rfl) (i := 2) (by decide +kernel) rfl
    rcases row with ⟨rfl,rfl⟩|rfl
    · exact (by decide +kernel : atPos z32 (14+2) ∉ z13) m
    exact (by decide +kernel : atPos z32 (21+2) ∉ z13) m
  apply haveMid s a no nh
  obtain ⟨l,w,rfl,_,_⟩ := s
  rw [← shortAgree w 'A' (by decide +kernel),← (Inverse.starts w).1]
  have len := (markOrder l).1
  rcases row with ⟨rfl,rfl⟩|rfl
  · exact relative (j := 6) a len (by decide +kernel)
  exact relative (j := 4) p len (by decide +kernel)

theorem restrictRight (h : possible pad extend (z13.map k) angle v) (kind : more distance v)
    (no : ¬ nearby pad extend (z13.map k)) : (v = lessC ∨ v = lessH) ∧ extra pad extend k := by
  obtain ⟨y,r,t,s,a,p,non⟩ := h
  have b := Amend.active s
  have d := availableD s a
  have last (q : position y v 26) (c : v = lessC ∨ v = lessH) : extra pad extend k := by
    have v5 := afterEnd s q c
    exact ⟨b,d,.inr ⟨reachBoth s a no v5,v5⟩⟩
  rcases options s a p non (forcedC b d no) kind with (⟨rfl,m⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨_,rfl,rfl⟩
  · refine ⟨.inl rfl,?_⟩
    rcases m with rfl|m|m|rfl
    · exact (innerImpossible s p).elim
    · exact ⟨b,d,.inl (insideOnly s a no p (.inl m))⟩
    · exact ⟨b,d,.inl (insideOnly s a no p (.inr m))⟩
    exact last p (.inl rfl)
  · exact ⟨.inr rfl,last p (.inr rfl)⟩
  · exact (absentSwap s a no p).elim
  exact (notInserted s a no p).elim

theorem omissionOnly : OmissionOnly := by
  intro pad extend x v edit h no
  have ⟨y,r,t,s,_,_,_⟩ := h
  obtain ⟨l,w,_,_,_⟩ := s
  rw [← w.2.2.2] at h no
  exact (restrictRight h edit no).1

theorem reduction : Reduction := by
  intro pad extend x
  constructor
  · rintro (h|⟨_,_,left⟩|⟨v,edit,h⟩)
    · exact .inl h
    · exact .inl (alterLeft left)
    by_cases no : nearby pad extend x
    · exact .inl no
    rcases omissionOnly _ _ _ _ edit h no with rfl|rfl
    · exact .inr (.inl h)
    exact .inr (.inr h)
  rintro (h|h|h)
  · exact .inl h
  · exact .inr (.inr ⟨_,.inr (.inl ⟨2,by decide +kernel,rfl⟩),h⟩)
  exact .inr (.inr ⟨_,.inr (.inl ⟨3,by decide +kernel,rfl⟩),h⟩)

theorem outcome : Outcome := by
  intro pad extend k
  constructor
  · rintro (h|⟨_,_,left⟩|⟨v,edit,h⟩)
    · exact .inl h
    · exact .inl (alterLeft left)
    by_cases no : nearby pad extend (z13.map k)
    · exact .inl no
    exact .inr (restrictRight h edit no).2
  rw [reduction]
  rintro (n|⟨b,d,m|⟨hit,v⟩⟩)
  · exact .inl n
  · exact .inr (.inl (placeMid b d m))
  exact .inr (placeEnd b d hit v)

theorem extraShape : ExtraShape := by
  intro pad extend k h no
  obtain ⟨b,d,m|⟨hit,v⟩⟩ := ((outcome _ _ _).mp h).resolve_left no
  · have z := forcedSmall b d no m.2.1
    exact .inl ⟨m,z.1,z.2,tight z⟩
  exact .inr ⟨hit,v,needsK b d no hit v⟩

end Zodiac.Omission
