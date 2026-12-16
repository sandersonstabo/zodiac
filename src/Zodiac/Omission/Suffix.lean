import Zodiac.Omission.Tight
import Zodiac.Omission.Final

namespace Zodiac.Omission

open Rotation Runs Counting Window Inverse Terms Projection Amend
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 38000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

theorem afterEnd (s : simultaneous pad extend (z13.map k) y) (p : position y v 26)
    (kind : v = lessC ∨ v = lessH) : finalFive extend k := by
  have front := Form.front (Amend.active s)
  obtain ⟨l,w,rfl,f,_⟩ := s
  have len := (markOrder l).1
  have i : l 'E' = 'I' := relative (j := 0) p len
    (by rcases kind with rfl|rfl <;> decide +kernel) |>.trans
      (by rcases kind with rfl|rfl <;> rfl)
  have n : l 'L' = 'N' := relative (j := 1) p len
    (by rcases kind with rfl|rfl <;> decide +kernel) |>.trans
      (by rcases kind with rfl|rfl <;> rfl)
  have z : l 'z' = 'C' ∨ l 'z' = 'H' := by
    rcases kind with rfl|rfl
    · exact .inr (relative (j := 2) p len (by decide +kernel))
    exact .inl (relative (j := 2) p len (by decide +kernel))
  have e : l 'P' = 'E' := relative (j := 3) p len
    (by rcases kind with rfl|rfl <;> decide +kernel) |>.trans
      (by rcases kind with rfl|rfl <;> rfl)
  have last : l 'W' = 'S' := relative (j := 4) p len
    (by rcases kind with rfl|rfl <;> decide +kernel) |>.trans
      (by rcases kind with rfl|rfl <;> rfl)
  obtain ⟨a,m,j,later⟩ := Inverse.starts w
  have ne : k 'A' ≠ 'S' := by
    rw [← shortAgree w 'A' (by decide +kernel),← a,← last]
    exact longSeparation (asReduced w.2.1 f) (by decide +kernel) (by decide +kernel)
  have ao : k 'A' = 'L' ∨ k 'A' = 'O' := by grind
  unfold finalFive
  rw [← shortAgree w 'E' (by decide +kernel),← shortAgree w 'N' (by decide +kernel),
    ← shortAgree w '0' (by decide +kernel),← shortAgree w 'K' (by decide +kernel),
    ← shortAgree w 'z' (by decide +kernel)]
  exact ⟨ao,i,m.symm.trans n,z,j.symm.trans e,fun h => (later h).symm.trans last⟩

theorem reachBoth (s : simultaneous pad extend (z13.map k) y) (a : position y angle r)
    (no : ¬ nearby pad extend (z13.map k)) (v : finalFive extend k) : both k := by
  have b := Amend.active s
  have d := availableD s a
  refine ⟨forcedC b d no,Classical.byContradiction fun nh => ?_⟩
  obtain ⟨_,e,n,c|h,zero,last⟩ := v
  · obtain ⟨six,away⟩ := forcedLate b d no nh e n c zero
    exact away (by rw [last six];decide +kernel)
  exact nh (List.mem_map.mpr ⟨'z',by decide +kernel,h⟩)

theorem absentSwap (s : simultaneous pad extend (z13.map k) y) (a : position y angle r)
    (no : ¬ nearby pad extend (z13.map k)) (p : position y exchanged 26) : False := by
  have nh : 'H' ∉ signs.map k := fun m => (by decide +kernel : atPos z32 (26+4) ∉ z13)
    (sharedLetter s p m (.inr rfl) (i := 4) (by decide +kernel) rfl)
  have b := Amend.active s
  have d := availableD s a
  have loc := locate s p
  obtain ⟨l,w,rfl,_,_⟩ := s
  have len := (markOrder l).1
  obtain ⟨_,n,e,_⟩ := Inverse.starts w
  have i : k 'E' = 'I' := (shortAgree w 'E' (by decide +kernel)).symm.trans
    (relative (j := 0) p len (by decide +kernel))
  have nn : k 'N' = 'N' := (shortAgree w 'N' (by decide +kernel)).symm.trans
    (n.symm.trans (relative (j := 1) p len (by decide +kernel)))
  have c : k 'z' = 'C' := (shortAgree w 'z' (by decide +kernel)).symm.trans
    (relative (j := 2) p len (by decide +kernel))
  have zero : k '0' = 'E' := (shortAgree w '0' (by decide +kernel)).symm.trans
    (e.symm.trans (relative (j := 3) p len (by decide +kernel)))
  rw [(forcedLate b d no nh i nn c zero).1] at loc
  exact (by decide +kernel : 26 ∉ locations true exchanged) loc

theorem needsK (b : base pad extend k) (d : openD extend k)
    (no : ¬ nearby pad extend (z13.map k)) (hit : both k) (v : finalFive extend k)
    (c : k 'z' = 'C') : k 'K' = 'S' := by
  by_cases six : extend = true
  · exact v.2.2.2.2.2 six
  apply Classical.byContradiction
  intro away
  apply no
  apply (fullRule _ _ _).mpr
  have spare := tailSpare b hit v.2.1
  obtain ⟨_,e,n,_,zero,_⟩ := v
  exact ⟨b,.inr ⟨d,.inr (.inr ⟨e,n,c,fun h => (six h).elim,away,by rw [zero];decide +kernel,.inl spare⟩)⟩⟩

end Zodiac.Omission
