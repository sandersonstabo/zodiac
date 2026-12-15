import Zodiac.Misprint.Vocabulary
import Zodiac.Misprint.Classification
import Zodiac.Misprint.Transfer

namespace Zodiac.Misprint

open Rotation

variable {p : Placement} {f : Copy} {k : Key Char}

theorem outerCircles (hp : layout p) (h : Realized p f k) : f 5 = '0' ∧ f 9 = '0' := by
  obtain ⟨a,ha,n,hn,m,hm,e,he,perm⟩ := support h.1 hp h.2
  have bounds := mem_long.mp (e_long hp)
  simp at ha hn hm he
  exact ⟨originalCopy (i := 5) (by decide) (by simp [perm.mem_iff]; omega),
    originalCopy (i := 9) (by decide) (by simp [perm.mem_iff]; omega)⟩

theorem usesCircle (hp : layout p) (h : Realized p f k) (i : Nat) (hi : i ∈ long)
    (he : k (f i) = 'E') : f i = '0' ∨ f i = f 7 := by
  obtain ⟨left,right⟩ := outerCircles hp h
  by_cases eq : f i = f 7
  · exact .inr eq
  left
  by_cases middle : f 7 = '0'
  · exact (force h.1 'E' 5 7 (by decide) (left.trans middle.symm) _ hi he).trans left
  have pair := filter_common (fun c => c != f 7) (h.1.2 'E')
  have view : project k 'E' (short.map f) = ['0',f 7,'0'] := by
    rw [projection h.1,show short.filter (fun i => decide (charAt i = 'E')) = [5,7,9] by decide]
    simp [left,right]
  have repeated : ['0',f 7,'0'].filter (fun c => c != f 7) = ['0','0'] := by simp [Ne.symm middle]
  rw [view,repeated] at pair
  apply doubled pair (.inl (by simp))
  exact .inr (List.mem_filter.mpr ⟨List.mem_filter.mpr
    ⟨List.mem_map_of_mem hi,decide_eq_true he⟩,bne_iff_ne.mpr eq⟩)

theorem onlyE : OnlyE := by
  intro p hp f k h i hi
  refine ⟨fun he => ?_, fun eq => eq.symm ▸ e_read h.1⟩
  by_cases matchSite : i = 17+p.2
  · exact matchSite
  have fi := intact hp h i hi matchSite
  have spare : f i ≠ '0' := fi ▸ (rare i hi).2.2
  have middle := (usesCircle hp h i hi he).resolve_left spare
  obtain ⟨a,n,m,e,⟨ha,hn,hm,he'⟩,perm⟩ := (completePatterns.1 _ hp f k h.1 h.2).2
  have wrong7 : 7 ∈ mistakes f := (wrong (by decide)).mpr fun eq => spare (middle.trans eq)
  have center : e = 7 := by
    have key := perm.mem_iff.mp wrong7
    simp at ha hn hm key
    omega
  have j : p.2 = 11 ∨ p.2 = 12 := by omega
  have unique : ∀ b ∈ [11,12], ∀ t ∈ long, original t = original (17+b) → t = 17+b :=
    by decide +kernel
  have shifted : f 7 = original (17+p.2) := by
    rcases consistency _ hp _ _ h.1 h.2 with atE|atSeven
    · have ex : 17+p.2 ∈ mistakes f := (wrong (i := 17+p.2) (by have hpos : 14 ≤ 17+p.2 ∧ 17+p.2 ≤ 45 := mem_long.mp (e_long hp); omega)).mpr
        fun eq => (rare _ (e_long hp)).2.2 (eq.symm.trans atE)
      have key := perm.mem_iff.mp ex
      simp at ha hn hm key
      omega
    · exact atSeven.2
  exact unique _ (by simp;omega) i hi (fi.symm.trans (middle.trans shifted))

end Zodiac.Misprint
