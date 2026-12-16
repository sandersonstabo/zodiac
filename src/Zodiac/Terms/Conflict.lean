import Zodiac.Terms.Opening

namespace Zodiac.Terms

open Rotation Runs Counting Window Inverse
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}

theorem possibleOpening (h : opening k a) (p : position (z32.map k) distance i) :
    (i,a) ∈ four := by
  have len := (markOrder k).1
  have ac := h.2.1
  have first := h.2.2.1
  rcases options h p (by decide +kernel) (by decide +kernel) with rfl|rfl|rfl|rfl
  · have aE : k 'A' = 'E' := relative (j := 4) p len (by decide +kernel)
    rw [← first,aE]
    decide +kernel
  · have aC : k 'A' = 'C' := relative (j := 2) p len (by decide +kernel)
    rw [← first,aC]
    decide +kernel
  · have cC : k 'C' = 'C' := relative (j := 2) p len (by decide +kernel)
    rw [← first,ac,cC]
    decide +kernel
  have cI : k 'C' = 'I' := relative (j := 0) p len (by decide +kernel)
  rw [← first,ac,cI]
  decide +kernel

def simpleKey (i : Nat) (a : Char) (c : Char) :=
  if c = 'A' ∨ c = 'C' then a else ((printAt distance i).lookup c).getD 'B'

theorem oneLink : OneLink := by
  intro a i
  constructor
  · rintro ⟨k,h,p⟩
    exact possibleOpening h p
  have checks : ∀ q ∈ four, opening (simpleKey q.1 q.2) q.2 ∧
      position (z32.map (simpleKey q.1 q.2)) distance q.1 := by
    unfold position
    decide +kernel
  exact fun h => ⟨simpleKey i a,checks (i,a) h⟩

theorem singular : Singular := by
  intro k a i h ha p
  have len := (markOrder k).1
  have ac := h.2.1
  have first := h.2.2.1
  rw [← first] at ha
  rcases options h p (by decide +kernel) (by decide +kernel) with rfl|rfl|rfl|rfl
  · exact ⟨rfl,relative (j := 3) p len (by decide +kernel),
      relative (j := 1) p len (by decide +kernel)⟩
  · have aC : k 'A' = 'C' := relative (j := 2) p len (by decide +kernel)
    rw [aC] at ha
    exact False.elim ((by decide +kernel : 'C' ∉ long) ha)
  · have cC : k 'C' = 'C' := relative (j := 2) p len (by decide +kernel)
    rw [ac,cC] at ha
    exact False.elim ((by decide +kernel : 'C' ∉ long) ha)
  have cI : k 'C' = 'I' := relative (j := 0) p len (by decide +kernel)
  rw [ac,cI] at ha
  exact False.elim ((by decide +kernel : 'I' ∉ long) ha)

theorem bothForms : BothForms := by
  intro pad extend x y t s p seen
  obtain ⟨k,w,rfl,f,g⟩ := s
  rw [← w.2.2.2] at seen
  have first : k 'A' ∈ long := (pins w f g).1 (.head _)
  have start : opening k (k 'A') := ⟨loneH g,(marked w).symm,rfl,seen⟩
  have o : k 'O' ∈ lone true ++ long := bands w f g 'O' (by decide +kernel)
  rw [(singular k _ t start first p).2.2] at o
  exact (by decide +kernel : 'N' ∉ lone true ++ long) o

theorem excludes : Excludes := by
  intro pad extend x y t s p
  have loc := locate s p
  rw [(narrow extend).2] at loc
  constructor
  · intro mem
    obtain ⟨k,w,rfl,f,g⟩ := s
    rw [← w.2.2.2] at mem
    have first : k 'A' ∈ long := (pins w f g).1 (.head _)
    have h := possibleOpening (k := k) (a := k 'A') ⟨loneH g,(marked w).symm,rfl,mem⟩ p
    have cant : ∀ q ∈ four, q.2 ∉ long := by decide +kernel
    exact cant _ h first
  intro mem
  obtain ⟨k,w,rfl,f,g⟩ := s
  rw [← w.2.2.2] at mem
  obtain ⟨c,hc,read⟩ := List.mem_map.mp mem
  have eq := shared (j := 2) p (by decide +kernel)
    (by decide +kernel : atPos distance 2 = 'C') (loneC g) read hc
  have cant : ∀ t ∈ [3,11,14,15,16,17,18,19,20], atPos z32 (t+2) ∉ z13 := by decide +kernel
  exact cant _ loc (eq.symm ▸ hc)

end Zodiac.Terms
