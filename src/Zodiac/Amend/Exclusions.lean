import Zodiac.Amend.Closed

namespace Zodiac.Amend

open Rotation Runs Counting Window Inverse Terms Projection
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 58000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

theorem ceilingC (h : replaceAt pad extend false 2 (z13.map k)) :
    base pad extend k ∧ openD extend k ∧ changedC pad k := by
  obtain ⟨_,b,_,ne,y,r,t,s,angleAt,p,non⟩ := h
  change b ≠ 'C' at ne
  change position y (distance.set 2 b) t at p
  have range := boundedC s angleAt p non
  refine ⟨active s,availableD s angleAt,?_⟩
  obtain ⟨l,w,rfl,f,g⟩ := s
  have len := (markOrder l).1
  have n : (distance.set 2 b).length = 6 := by rw [List.length_set];rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at range
  rcases range with rfl|rfl|rfl|rfl
  · have o : l 'O' = b := relative (j := 2) p len (by omega)
    have bracket : l '[' = 'E' := relative (j := 4) p len (by omega)
    have first : l 'A' = 'S' := relative (j := 5) p len (by omega)
    refine .inl ⟨outerH w g p (.inl rfl),byO w f g (by rwa [o]) ?_
      (fun _ => .inr (.inr ⟨first,bracket⟩))⟩
    rw [← first]
    exact Ne.symm (missesA w f)
  · right
    left
    rw [← shortAgree w 'M' (by decide +kernel),← shortAgree w '[' (by decide +kernel)]
    exact ⟨relative (j := 3) p len (by omega),relative (j := 1) p len (by omega)⟩
  · exact .inl ⟨outerH w g p (.inr rfl),bySpan w f g p ne⟩
  right
  right
  rw [← shortAgree w 'E' (by decide +kernel),← shortAgree w 'N' (by decide +kernel),
    ← shortAgree w 'z' (by decide +kernel),← (Inverse.starts w).2.1]
  exact ⟨relative (j := 3) p len (by omega),relative (j := 4) p len (by omega),
    relative (j := 5) p len (by omega)⟩

theorem atEnd (w : witness l extend (z13.map k)) (f : fits l (small pad)) (g : fits l (large pad))
    (p : position (z32.map l) (distance.set 3 b) 26) :
    lateH pad extend k := by
  have len := (markOrder l).1
  have n : (distance.set 3 b).length = 6 := by rw [List.length_set];rfl
  have z : l 'z' = 'C' := relative (j := 2) p len (by omega)
  have s : l '9' = 'S' := relative (j := 5) p len (by omega)
  have e : l 'W' = 'E' := relative (j := 4) p len (by omega)
  have away (c : Char) (m : c ∈ "K0".toList) : l c ≠ 'S' := by
    have test : ∀ c ∈ "K0".toList, c ∈ z13 ++ z32 ∧ Runs.blocked '9' c := by decide +kernel
    rw [← s]
    exact Ne.symm (longSeparation (asReduced w.2.1 f) (test _ m).1 (test _ m).2)
  unfold lateH
  rw [← shortAgree w 'E' (by decide +kernel),← shortAgree w 'N' (by decide +kernel),
    ← shortAgree w 'z' (by decide +kernel),← shortAgree w 'K' (by decide +kernel),
    ← shortAgree w '0' (by decide +kernel),← (Inverse.starts w).2.1]
  refine ⟨relative (j := 0) p len (by omega),relative (j := 1) p len (by omega),
    z,fun ex => ((Inverse.starts w).2.2.2 ex).symm.trans e,
    away _ (by decide +kernel),away _ (by decide +kernel),?_⟩
  unfold room root
  rw [← agrees w.2.2.2]
  have no : l 'O' ≠ l '9' := (pins w f g).2.2.2
  rw [s] at no
  rcases (pins w f g).2.1 with ⟨mem,free⟩|⟨mem,outside⟩
  · exact .inl ⟨_,mem,fun eq => free (List.mem_map.mpr ⟨'z',by decide +kernel,z.trans eq.symm⟩),free⟩
  change l 'O' ∈ ['L','O','S'] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  change l 'O' ∉ (signs.map l).take 6 at outside
  rcases mem with eq|eq|eq
  · exact .inr (.inl (eq ▸ outside))
  · exact .inr (.inr (eq ▸ outside))
  exact (no eq).elim

theorem ceilingH (h : replaceAt pad extend false 3 (z13.map k)) :
    base pad extend k ∧ openD extend k ∧ changedH pad extend k := by
  obtain ⟨_,b,_,_,y,r,t,s,angleAt,p,_⟩ := h
  refine ⟨active s,availableD s angleAt,?_⟩
  by_cases seen : 'C' ∈ signs.map k
  · have m := (crossings _ _ _ y t 3 b (by decide +kernel) s p).1
      (List.map_subset k (by decide +kernel) seen)
    have endAt : t = 26 := by omega
    subst t
    obtain ⟨l,w,rfl,f,g⟩ := s
    exact .inr (atEnd w f g p)
  exact .inl seen

end Zodiac.Amend
