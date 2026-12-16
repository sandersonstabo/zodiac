import Zodiac.Projection.Statements

namespace Zodiac.Projection

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {both : Bool} {b : Char}

def middle := "TGX6FDVMRE#?H8%j".toList

theorem interior (s : simultaneous pad extend x (z32.map k))
    (p : position (z32.map k) angle r) : ∃ c ∈ middle, k c = 'D' := by
  have loc := locate s p
  rw [(narrow extend).1] at loc
  have check : ∀ r ∈ [14,15,16,17,18,19], r+2 < z32.length ∧ atPos z32 (r+2) ∈ middle :=
    by decide +kernel
  obtain ⟨len,inMid⟩ := check r loc
  have h := relative (j := 2) p (markOrder k).1 (by decide +kernel)
  rw [aligned len,← Inverse.atIndex len] at h
  exact ⟨_,inMid,h⟩

theorem leaveD (w : witness k extend x) (f : fits k (small pad))
    {c : Char} (m : c ∈ middle) (e : k c = 'D') :
    'D' ∉ (signs.map k).take (leadingCount extend) := by
  obtain ⟨wheel,_,len,xs,ys⟩ := f 'D'
  have privateSign : ∀ c ∈ middle, c ∈ z32 ∧ c ∉ "AN0K".toList ∧ c ∉ "CLPW".toList := by decide +kernel
  have other : ∀ d ∈ "CLPW".toList, d ∈ z32 ∧ d ∉ "AN0K".toList := by decide +kernel
  have only (a : Char) (ha : a ∈ "AN0K".toList) (b : Char) (hb : b ∈ "CLPW".toList)
      (same : k b = k a) : k a ≠ 'D' := by
    intro eq
    obtain ⟨mc,ca,cb⟩ := privateSign c m
    obtain ⟨mb,ba⟩ := other b hb
    have wc := seenOnWheel xs ys (List.mem_append_right _ mc) e
    have wb := seenOnWheel xs ys (List.mem_append_right _ mb) (same.trans eq)
    have wa := seenOnWheel xs ys (List.mem_append_left _ ((show "AN0K".toList ⊆ z13 by decide +kernel) ha)) eq
    have ac : a ≠ c := by rintro rfl; exact ca ha
    have ab : a ≠ b := by rintro rfl; exact ba ha
    have bc : b ≠ c := by rintro rfl; exact cb hb
    have nd : [a,b,c].Nodup := by simp [ac,ab,bc]
    have sub : [a,b,c] ⊆ wheel := by simp [wa,wb,wc]
    have low : 3 ≤ wheel.length := nd.length_le_of_subset sub
    have high : small pad 'D' = 2 := by cases pad <;> decide +kernel
    omega
  obtain ⟨ac,nl,zp,kw⟩ := Inverse.starts w
  have one := Ne.symm (only _ (by decide +kernel) _ (by decide +kernel) ac)
  have two := Ne.symm (only _ (by decide +kernel) _ (by decide +kernel) nl)
  have three := Ne.symm (only _ (by decide +kernel) _ (by decide +kernel) zp)
  cases extend
  · change 'D' ∉ [k 'A',k 'N',k '0']
    simp [one,two,three]
  have four := Ne.symm (only _ (by decide +kernel) _ (by decide +kernel) (kw rfl))
  change 'D' ∉ [k 'A',k 'N',k '0',k 'K']
  simp [one,two,three,four]

theorem restriction (h : admits pad extend both x) : accepts (rule pad extend both) x := by
  obtain ⟨y,t,s,p,other⟩ := h
  obtain ⟨nh,nc⟩ := excludes _ _ _ _ _ s p
  obtain ⟨k,w,rfl,f,g⟩ := s
  have sub : signs.map k ⊆ x := by
    rw [← w.2.2.2]
    exact List.map_subset k (by decide +kernel)
  refine ⟨k,⟨needed w w f g,(pins w f g).1,fun h => nc (sub h),fun h => nh (sub h),?_⟩,w.2.2.2⟩
  intro b
  obtain ⟨r,rad,_⟩ := other b
  obtain ⟨c,m,e⟩ := interior ⟨k,w,rfl,f,g⟩ rad
  exact leaveD w f m e

end Zodiac.Projection
