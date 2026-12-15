import Zodiac.Misprint.Charges

namespace Zodiac.Misprint

def separate (p : Placement) (s : Bool) (a n m e : Nat) : Prop :=
  (a = 1 ∨ a = 12 ∨ a = aSite p s) ∧ (n = 3 ∨ n = 11) ∧
  (m = 8 ∨ m = 13 ∨ m = nSite p s) ∧ (e = tip s ∨ e = 7 ∨ e = eSite p)

variable {f : Copy} {k : Key Char} {p : Placement} {s : Bool} {a n m e : Nat}

theorem distinct (hp : layout p) (d : separate p s a n m e) : [a,n,m,e].Nodup := by
  have i := (a_ok p s).1
  have j := (n_ok hp s).1
  have t : tip s = 5 ∨ tip s = 9 := by cases s <;> decide
  have pair : 14 ≤ aSite p s ∧ 14 ≤ nSite p s ∧ 14 ≤ eSite p ∧
      aSite p s ≠ nSite p s ∧ aSite p s ≠ eSite p ∧ nSite p s ≠ eSite p := by
    unfold layout at hp
    unfold eSite
    omega
  clear hp i j
  unfold separate at d
  simp
  omega

theorem charges (h : Correct f k p) (hp : layout p) (s : Bool) :
    ∃ a n m e, separate p s a n m e ∧ [a,n,m,e] ⊆ mistakes f := by
  obtain ⟨a,ha,ia⟩ := a_hit h hp s
  obtain ⟨n,hn,inn⟩ := mismatch h
  obtain ⟨m,hm,im⟩ := n_hit h hp s
  obtain ⟨e,he,ie⟩ := e_hit h hp s
  refine ⟨a,n,m,e,?_,?_⟩
  · simp at ha hn hm he
    exact ⟨ha,hn,hm,he⟩
  · intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl|rfl <;> assumption

theorem minimum (h : Correct f k p) (hp : layout p) : 4 ≤ (mistakes f).length := by
  obtain ⟨_,_,_,_,d,subset⟩ := charges h hp false
  exact (distinct hp d).length_le_of_subset subset

theorem exact_of_subset {xs ys : List Nat} (hn : xs.Nodup)
    (hy : ys.Nodup) (sub : xs ⊆ ys) (len : ys.length ≤ xs.length) : ys.Perm xs := by
  rw [List.perm_ext_iff_of_nodup hy hn]
  intro i
  refine ⟨fun hi => ?_,fun b => sub b⟩
  apply Classical.byContradiction
  intro absent
  have extended : (i :: xs).Nodup := List.nodup_cons.mpr ⟨absent,hn⟩
  have v := extended.length_le_of_subset (l₂ := ys) (by
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hi
    · exact sub hj)
  simp only [List.length_cons] at v
  omega

theorem uniquePositions (f : Copy) : (mistakes f).Nodup := by
  have both : (short ++ long).Nodup := by decide +kernel
  exact both.sublist List.filter_sublist

theorem saturated (h : Correct f k p) (hp : layout p) (count : (mistakes f).length = 4)
    (s : Bool) : ∃ a n m e, separate p s a n m e ∧ (mistakes f).Perm [a,n,m,e] := by
  obtain ⟨a,n,m,e,d,t⟩ := charges h hp s
  exact ⟨a,n,m,e,d,exact_of_subset (distinct hp d) (uniquePositions f) t (by simp [count])⟩

end Zodiac.Misprint
