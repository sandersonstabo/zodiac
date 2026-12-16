import Zodiac.Amend.Spare

namespace Zodiac.Amend

open Rotation Runs Counting Window Inverse Terms Projection
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 58000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

theorem shortAgree (w : witness l extend (z13.map k)) (c : Char) (hc : c ∈ signs) :
    l c = k c := List.map_inj_left.mp (agrees w.2.2.2) c hc

theorem outerH (w : witness k extend (z13.map l)) (g : fits k (large pad))
    (p : position (z32.map k) (distance.set 2 b) t) (distanceOnly : t = 3 ∨ t = 11) :
    'H' ∉ signs.map l := by
  intro m
  have mem : 'H' ∈ z13.map k := by
    rw [w.2.2.2]
    exact List.map_subset l (by decide +kernel) m
  obtain ⟨whereH,_⟩ := overlaps p 3 (by decide +kernel) (by decide +kernel) rfl (loneH g) mem
  rcases distanceOnly with rfl|rfl
  · exact (by decide +kernel : atPos z32 (3+3) ∉ z13) whereH
  exact (by decide +kernel : atPos z32 (11+3) ∉ z13) whereH

theorem byO (w : witness k extend (z13.map l)) (f : fits k (small pad)) (g : fits k (large pad))
    (ne : k 'O' ≠ 'C') (noS : k 'O' ≠ 'S')
    (whenO : k 'O' = 'O' → k 'M' = 'O' ∨ k '[' = 'O' ∨ (k 'A' = 'S' ∧ k '[' = 'E')) :
    sideRoom pad l := by
  have same := agrees w.2.2.2
  have outside : k 'O' ∉ root l := by
    unfold root
    rw [← same]
    exact freeO w f
  rcases (pins w f g).2.1 with ⟨mem,free⟩|⟨mem,_⟩
  · exact .inl ⟨_,mem,ne,by rwa [← same]⟩
  change k 'O' ∈ ['L','O','S'] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with eq|eq|eq
  · exact .inr (.inl (eq ▸ outside))
  · right
    right
    rw [← shortAgree w 'M' (by decide +kernel),← shortAgree w '[' (by decide +kernel),
      ← shortAgree w 'A' (by decide +kernel)]
    rcases whenO eq with m|h|pair
    · exact .inl m
    · exact .inr (.inl h)
    exact .inr (.inr ⟨pair.1,pair.2,eq ▸ outside⟩)
  exact (noS eq).elim

theorem bySpan (w : witness k extend (z13.map l)) (f : fits k (small pad)) (g : fits k (large pad))
    (p : position (z32.map k) (distance.set 2 b) 11) (ne : b ≠ 'C') : sideRoom pad l := by
  have len := (markOrder k).1
  have n : (distance.set 2 b).length = 6 := by rw [List.length_set];rfl
  have x : k '8' = 'I' := relative (j := 0) p len (by omega)
  have y : k '?' = 'N' := relative (j := 1) p len (by omega)
  have o : k 'O' = b := relative (j := 2) p len (by omega)
  have s : k 'G' = 'S' := relative (j := 5) p len (by omega)
  have sep : k 'O' ≠ k 'G' := longSeparation (asReduced w.2.1 f) (by decide +kernel) (by decide +kernel)
  apply byO w f g (by rw [o];exact ne) (by rw [← s];exact sep)
  intro eq
  by_cases m : k 'M' = 'O'
  · exact .inl m
  by_cases h : k '[' = 'O'
  · exact .inr (.inl h)
  have lim := spanO w f g
  have a := missesA w f
  rw [eq] at a
  rw [x,y,eq,show small pad 'O' = 4 by cases pad <;> decide +kernel] at lim
  simp only [List.count_cons,List.count_nil,beq_iff_eq] at lim
  simp [m,h,a] at lim
  split at lim <;> split at lim <;> omega

theorem boundedC (s : simultaneous pad extend x y)
    (a : position y angle r) (v : position y (distance.set 2 b) t)
    (non : apart angle (distance.set 2 b) r t) : t ∈ [3,6,11,23] := by
  have test : ∀ r ∈ [14,15,16,17,18,19], ∀ t ∈ compatible distance 2,
      apart angle distance r t → t ∈ [3,6,11,23] := by decide +kernel
  have range := locate s a
  rw [(narrow extend).1] at range
  unfold Terms.apart at non
  rw [List.length_set] at non
  exact test _ range _ (wild s v) non

end Zodiac.Amend
