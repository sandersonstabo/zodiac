import Zodiac.Inverse.Gap

namespace Zodiac.Inverse

open Rotation Runs Counting Window

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {a : Char} {i j n : Nat}

def rank (k : Key Char) (a : Char) (v : Word) (i : Nat) :=
  (project k a (v.take i)).length

theorem rankCount (k : Key Char) (a : Char) (v : Word) (i : Nat) :
    rank k a v i = ((v.map k).take i).count a := by
  unfold rank project
  rw [← List.map_take,List.count_eq_length_filter,List.filter_map,List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro c _
  by_cases e : k c = a <;> simp [e]

theorem atRank (h : i < v.length) (yes : k v[i] = a) :
    ∃ b : rank k a v i < (project k a v).length, (project k a v)[rank k a v i] = v[i] := by
  have sub : v.take (i+1) <+: v := List.take_prefix _ _
  obtain ⟨z,hz⟩ := sub
  have app : project k a v = project k a (v.take i) ++ v[i] :: project k a z := by
    calc
      _ = project k a (v.take (i+1) ++ z) := by rw [hz]
      _ = _ := by rw [List.take_succ_eq_append_getElem h]; simp only [project,List.filter_append]; simp [yes]
  have low : rank k a v i < (project k a v).length := by
    rw [app,List.length_append]
    simp [rank]
  refine ⟨low,?_⟩
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem low,app]
  simp [rank]

theorem source (h : j < (project k a v).length) :
    ∃ i, ∃ hi : i < v.length, k v[i] = a ∧ rank k a v i = j ∧ v[i] = (project k a v)[j] := by
  induction v generalizing j with
  | nil => simp [project] at h
  | cons c v ih =>
    by_cases pos : k c = a
    · cases j with
      | zero =>
        refine ⟨0,by simp,pos,rfl,?_⟩
        simp [project,pos]
      | succ j =>
        obtain ⟨i,hi,yes,e,d⟩ := ih (j := j) (by simpa [project,pos] using h)
        refine ⟨i+1,by simp [hi],yes,?_,?_⟩
        · simpa [rank,project,pos] using e
        simpa [project,pos] using d
    obtain ⟨i,hi,yes,e,d⟩ := ih (j := j) (by simpa [project,pos] using h)
    refine ⟨i+1,by simp [hi],yes,?_,?_⟩
    · simpa [rank,project,pos] using e
    simpa [project,pos] using d

theorem ordered (h : i ≤ j) : rank k a v i ≤ rank k a v j := by
  exact ((List.take_sublist_take_left h).filter _).length_le

theorem strictlyOrdered (hi : i < v.length) (yes : k v[i] = a) (lt : i < j) :
    rank k a v i < rank k a v j := by
  have eq : rank k a v (i+1) = rank k a v i + 1 := by
    unfold rank
    rw [List.take_succ_eq_append_getElem hi]
    simp only [project,List.filter_append]; simp [yes]
  rw [Nat.lt_iff_add_one_le,← eq]
  exact ordered lt

theorem reflected {b c : Nat} (h : b < c) (bi : rank k a v i = b) (cj : rank k a v j = c) : i < j := by
  apply Nat.lt_of_not_ge
  intro bad
  have w := ordered (k := k) (a := a) (v := v) bad
  omega

end Zodiac.Inverse
