import Zodiac.Amend.Rename

namespace Zodiac.Amend

open Rotation Runs Counting Window Inverse Terms Projection
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 58000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

theorem spanO (w : witness k extend x) (f : fits k (small pad)) (g : fits k (large pad)) :
    [k 'O',k 'k',k '[',k 'A',k 'M',k 'f',k '8',k '?'].count (k 'O') = small pad (k 'O') := by
  have cycles := ((fitsBoth w.2.1 pad).mp ⟨f,g⟩).1
  have eq := cycles (5,13) (by decide +kernel)
  change ((z32.map k).take 5).count (k 'O') + small pad (k 'O') =
    (((z32.map k).take 5) ++ [k 'O',k 'k',k '[',k 'A',k 'M',k 'f',k '8',k '?']).count (k 'O') at eq
  rw [List.count_append] at eq
  exact Nat.add_left_cancel eq.symm

theorem missesA (w : witness k extend x) (f : fits k p) : k 'A' ≠ k 'O' :=
  fun e => freeO w f (by rw [← e]; exact .head _)

theorem nSpare (w : witness k extend x) (f : fits k (small pad)) (g : fits k (large pad))
    (p : position (z32.map k) (distance.set 1 b) 7) : room pad k := by
  have len := (markOrder k).1
  have h : k '[' = 'I' := relative (j := 0) p len (by simp [show distance.length = 6 from rfl])
  have m : k 'M' = 'C' := relative (j := 2) p len (by simp [show distance.length = 6 from rfl])
  have j : k 'f' = 'H' := relative (j := 3) p len (by simp [show distance.length = 6 from rfl])
  have eight : k '8' = 'E' := relative (j := 4) p len (by simp [show distance.length = 6 from rfl])
  have last : k '?' = 'S' := relative (j := 5) p len (by simp [show distance.length = 6 from rfl])
  rcases (pins w f g).2.1 with ⟨l,no⟩|⟨big,_⟩
  · exact ⟨_,l,fun e => no (List.mem_map.mpr ⟨'M',by decide +kernel,m.trans e.symm⟩),no⟩
  have count := spanO w f g
  rw [h,m,j,eight,last] at count
  have av := missesA w f
  have rule (o : Char) (v : o ∈ long) : small pad o = firstSize o := by
    revert o
    cases pad <;> decide +kernel
  rw [rule _ big] at count
  change k 'O' ∈ ['L','O','S'] at big
  simp only [List.mem_cons,List.not_mem_nil,or_false] at big
  rcases big with u|u|u <;> rw [u] at count av <;> simp only [List.count_cons,List.count_nil,beq_iff_eq] at count <;>
      simp [av,firstSize] at count <;> split at count <;> omega

theorem anew (h : replaceAt pad extend false 1 (z13.map k)) (no : ¬ admits pad extend true (z13.map k)) :
    base pad extend k ∧ openD extend k ∧ changedN pad k := by
  obtain ⟨_,b,_,_,y,r,t,s,left,right,_⟩ := h
  change position y (distance.set 1 b) t at right
  have base := active s
  have nd := availableD s left
  have check := crossings _ _ _ _ t 1 b (by decide +kernel) s right
  have nh : 'H' ∉ z13.map k := by
    intro hx
    have f := check.2 hx
    omega
  have nh' : 'H' ∉ signs.map k := fun h => nh (List.map_subset k (by decide +kernel) h)
  have cm : 'C' ∈ signs.map k := Classical.byContradiction fun nc =>
    no (exactIff.mpr ⟨base,⟨nc,nh'⟩,nd⟩)
  have cy := check.1 (List.map_subset k (by decide +kernel) cm)
  have here : t = 7 := by omega
  subst t
  obtain ⟨l,w,rfl,f,g⟩ := s
  have transfer := agrees w.2.2.2
  have h : l '[' = 'I' := relative (j := 0) right (markOrder l).1 (by simp [show distance.length = 6 from rfl])
  have m : l 'M' = 'C' := relative (j := 2) right (markOrder l).1 (by simp [show distance.length = 6 from rfl])
  have u : room pad k := by
    unfold room
    rw [← transfer]
    exact nSpare w f g right
  refine ⟨base,nd,u,nh',?_,?_⟩
  · exact (List.map_inj_left.mp transfer.symm 'M' (by decide +kernel)).trans m
  exact (List.map_inj_left.mp transfer.symm '[' (by decide +kernel)).trans h

theorem nIncluded (h : replaceAt pad extend false 1 (z13.map k))
    (no : ¬ admits pad extend true (z13.map k)) : replaceAt pad extend false 2 (z13.map k) := by
  obtain ⟨b,d,c⟩ := anew h no
  exact canTrade b d c.2.1 c.1

end Zodiac.Amend
