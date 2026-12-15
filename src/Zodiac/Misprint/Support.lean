import Zodiac.Misprint.Ending
import Zodiac.Misprint.Patterns

namespace Zodiac.Misprint

open Rotation

variable {p : Placement} {f : Copy} {k : Key Char}

theorem longSite (h : Correct f k p) (hp : layout p) (n : (mistakes f).length = 4)
    {i : Nat} (hi : i ∈ mistakes f) : i ≤ 13 ∨ i = eSite p := by
  rcases List.mem_append.mp (List.mem_filter.mp hi).1 with t|t
  · exact .inl (mem_short.mp t).2
  · have b : exception p i := Classical.byContradiction (fun o => untouched h hp n i t o hi)
    exact .inr ((of_decide_eq_true (List.all_eq_true.mp (passes h hp n).1 i t)) b)

theorem support (h : Correct f k p) (hp : layout p) (count : (mistakes f).length = 4) :
    ∃ a ∈ [1,12], ∃ n ∈ [3,11], ∃ m ∈ [8,13], ∃ e ∈ [7,eSite p],
      (mistakes f).Perm [a,n,m,e] := by
  obtain ⟨a,n,m,e,d,perm⟩ := saturated h hp count false
  have i := (a_ok p false).1
  have j := (n_ok hp false).1
  have ai := longSite h hp count (perm.mem_iff.mpr (show a ∈ [a,n,m,e] by simp))
  have mi := longSite h hp count (perm.mem_iff.mpr (show m ∈ [a,n,m,e] by simp))
  have kept : 5 ∉ mistakes f := by
    obtain ⟨u,v,w,t,z,full⟩ := saturated h hp count true
    have hi : 14 ≤ aSite p true ∧ 14 ≤ nSite p true ∧ 14 ≤ eSite p := by
      have r := (a_ok p true).1
      have s := (n_ok hp true).1
      unfold layout at hp
      unfold eSite
      omega
    rw [full.mem_iff]
    simp
    unfold separate at z
    have nine : tip true = 9 := rfl
    omega
  have nz : e ≠ 5 := fun eq => kept (perm.mem_iff.mpr (by simp [eq]))
  have five : tip false = 5 := rfl
  obtain ⟨da,dn,dm,de⟩ := d
  refine ⟨a,?_,n,by simpa using dn,m,?_,e,?_,perm⟩
  · unfold layout at hp
    unfold eSite at ai
    simp
    omega
  · unfold layout at hp
    unfold eSite at mi
    simp
    omega
  · simp
    omega

theorem originalCopy {i : Nat} (hi : i ∈ short ++ long) (ok : i ∉ mistakes f) :
    f i = original i := by
  apply Classical.byContradiction
  intro bad
  exact ok (List.mem_filter.mpr ⟨hi,bne_iff_ne.mpr bad⟩)

theorem sameE (h : Correct f k p) (hp : layout p)
    (left : f 5 = '0') (right : f 9 = '0') :
    f (eSite p) = '0' ∨ f 7 = f (eSite p) := by
  have visible : f (eSite p) ∈ project k 'E' (long.map f) :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem (e_long hp),decide_eq_true (e_read h)⟩
  have first : project k 'E' (short.map f) = ['0',f 7,'0'] := by
    rw [projection h,show short.filter (fun i => decide (charAt i = 'E')) = [5,7,9] by decide]
    simp [left,right]
  by_cases eq : f 7 = f (eSite p)
  · exact .inr eq
  by_cases same : f 7 = '0'
  · exact .inl (Eq.trans (force h 'E' 5 7 (by decide) (left.trans same.symm) _ (e_long hp)
      (e_read h)) left)
  have good := filter_common (fun c => c != f 7) (h.2 'E')
  rw [first] at good
  have collapsed : ['0',f 7,'0'].filter (fun c => c != f 7) = ['0','0'] := by simp [Ne.symm same]
  rw [collapsed] at good
  exact .inl (doubled good (.inl (by simp))
    (.inr (List.mem_filter.mpr ⟨visible,bne_iff_ne.mpr (Ne.symm eq)⟩)))

end Zodiac.Misprint
