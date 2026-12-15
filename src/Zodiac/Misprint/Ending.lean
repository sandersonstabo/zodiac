import Zodiac.Misprint.Restriction

namespace Zodiac.Misprint

variable {p : Placement} {f : Copy} {k : Key Char}

theorem forcedPosition (h : Correct f k p) (hp : layout p) (count : (mistakes f).length = 4)
    (order : p.1 < p.2) :
    ∃ a ∈ [1,12], ∃ n ∈ [3,11], ∃ m ∈ [8,13], (mistakes f).Perm [a,n,m,40] := by
  have v := necessary h hp count
  unfold possible at v
  have e : eSite p = 40 := by unfold eSite; omega
  have right : k (f 40) = 'E' := e ▸ e_read h
  have left : k 'E' = 'L' := (stable h hp count ('E','L') (by decide)).1
  have bad : 40 ∈ mistakes f := by
    refine (wrong (by decide)).mpr ?_
    intro z
    rw [z,show original 40 = 'E' by decide,left] at right
    contradiction
  have lim (i : Nat) (hi : i ∈ mistakes f) : i ≤ 13 ∨ i = 40 := by
    have mem := (List.mem_filter.mp hi).1
    rcases List.mem_append.mp mem with t|t
    · exact .inl (mem_short.mp t).2
    · have b : exception p i := Classical.byContradiction (fun o => untouched h hp count i t o hi)
      exact .inr (Eq.trans ((of_decide_eq_true (List.all_eq_true.mp (passes h hp count).1 i t)) b) e)
  obtain ⟨a,n,m,w,d,perm⟩ := saturated h hp count false
  have na := (a_ok p false).1
  have nn := (n_ok hp false).1
  have ai := lim a (perm.mem_iff.mpr (by simp))
  have mi := lim m (perm.mem_iff.mpr (by simp))
  have at40 := perm.mem_iff.mp bad
  simp at at40
  unfold separate at d
  obtain ⟨da,dn,dm,_⟩ := d
  have a' : a = 1 ∨ a = 12 := by omega
  have m' : m = 8 ∨ m = 13 := by omega
  have w' : w = 40 := by omega
  exact ⟨a,by simpa using a',n,by simpa using dn,m,by simpa using m',w' ▸ perm⟩

theorem forced (h : Correct f k p) (hp : layout p) (count : (mistakes f).length = 4)
    (order : p.1 < p.2) : Forced f := by
  have shape := forcedPosition h hp count order
  refine ⟨?_,shape⟩
  obtain ⟨a,ha,n,hn,m,hm,perm⟩ := shape
  simp at ha hn hm
  have first : f 5 = '0' := by
    have good : 5 ∉ mistakes f := by simp [perm.mem_iff]; omega
    exact Classical.byContradiction fun ne => good ((wrong (by decide)).mpr ne)
  have second : f 7 = '0' := by
    have good : 7 ∉ mistakes f := by simp [perm.mem_iff]; omega
    exact Classical.byContradiction fun ne => good ((wrong (by decide)).mpr ne)
  have v := necessary h hp count
  unfold possible at v
  have e : eSite p = 40 := by unfold eSite; omega
  exact Eq.trans (force h 'E' 5 7 (by decide) (first.trans second.symm) 40 (by decide)
    (e ▸ e_read h)) first

end Zodiac.Misprint
