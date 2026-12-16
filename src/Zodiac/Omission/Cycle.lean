import Zodiac.Omission.Options

namespace Zodiac.Omission

open Rotation Runs Counting Window Inverse Terms Projection Amend
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 38000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

theorem innerImpossible (s : simultaneous pad extend x y) (p : position y lessC 9) : False := by
  obtain ⟨k,w,rfl,f,g⟩ := s
  have len := (markOrder k).1
  have m : k 'M' = 'I' := relative (j := 0) p len (by decide +kernel)
  have first : k 'f' = 'N' := relative (j := 1) p len (by decide +kernel)
  have eight : k '8' = 'H' := relative (j := 2) p len (by decide +kernel)
  have last : k '?' = 'E' := relative (j := 3) p len (by decide +kernel)
  have endAt : k 'O' = 'S' := relative (j := 4) p len (by decide +kernel)
  have av := missesA w f
  have count := spanO w f g
  rw [m,first,eight,last,endAt,show small pad 'S' = 4 by cases pad <;> decide +kernel] at count
  rw [endAt] at av
  simp only [List.count_cons,List.count_nil,beq_iff_eq] at count
  simp [av] at count
  split at count <;> split at count <;> omega

theorem insertedSpare (s : simultaneous pad extend (z13.map k) y)
    (p : position y (distance.insertIdx 2 b) 6) : room pad k := by
  obtain ⟨l,w,rfl,f,g⟩ := s
  have len := (markOrder l).1
  have h : l '[' = 'N' := relative (j := 1) p len (by change _ < 7;decide +kernel)
  have m : l 'M' = 'C' := relative (j := 3) p len (by change _ < 7;decide +kernel)
  have j : l 'f' = 'H' := relative (j := 4) p len (by change _ < 7;decide +kernel)
  have eight : l '8' = 'E' := relative (j := 5) p len (by change _ < 7;decide +kernel)
  have last : l '?' = 'S' := relative (j := 6) p len (by change 6 < 7;decide +kernel)
  rcases (pins w f g).2.1 with ⟨alone,no⟩|⟨big,_⟩
  · refine ⟨_,alone,fun e => no (List.mem_map.mpr ⟨'M',by decide +kernel,m.trans e.symm⟩),?_⟩
    rwa [← agrees w.2.2.2]
  have count := spanO w f g
  rw [h,m,j,eight,last] at count
  have av := missesA w f
  rw [(Form.sizes pad big).2.1] at count
  change l 'O' ∈ ['L','O','S'] at big
  simp only [List.mem_cons,List.not_mem_nil,or_false] at big
  rcases big with v|v|v <;> rw [v] at count av <;>
    simp only [List.count_cons,List.count_nil,beq_iff_eq] at count <;>
    simp [av,firstSize] at count <;> split at count <;> omega

theorem forcedC (b : base pad extend k) (d : openD extend k)
    (no : ¬ nearby pad extend (z13.map k)) : 'C' ∈ signs.map k := by
  exact Classical.byContradiction fun away => no ((fullRule _ _ _).mpr ⟨b,.inr ⟨d,.inr (.inl away)⟩⟩)

theorem noCMove (b : base pad extend k) (d : openD extend k)
    (no : ¬ nearby pad extend (z13.map k)) (nh : 'H' ∉ signs.map k) : ¬ sideRoom pad k :=
  fun m => no ((fullRule _ _ _).mpr ⟨b,.inr ⟨d,.inl (.inl ⟨nh,m⟩)⟩⟩)

theorem notInserted (s : simultaneous pad extend (z13.map k) y) (a : position y angle r)
    (no : ¬ nearby pad extend (z13.map k)) (v : position y (distance.insertIdx 2 b) 6) : False := by
  have nh : 'H' ∉ signs.map k := fun m => (by decide +kernel : atPos z32 (6+4) ∉ z13)
    (sharedLetter s v m (.inr rfl) (i := 4) (by change 4 < 7;decide +kernel) rfl)
  exact noCMove (Amend.active s) (availableD s a) no nh (.inl (insertedSpare s v))

end Zodiac.Omission
