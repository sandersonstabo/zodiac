import Zodiac.Ends.Reverse

namespace Zodiac.Ends

open Rotation

theorem firstOrder {x : Word} (h : reduced x.eraseDups outgoing = outgoing) :
    project x.eraseDups outgoing = ['A','E','z','M','['] := by
  have k := (inverse (project x.eraseDups outgoing)).1
  rw [←k,show weave (project x.eraseDups outgoing) = outgoing from h]
  decide +kernel

theorem partialOrder {x : Word} (h : reduced x.eraseDups outgoing = outgoing) (k : Nat) :
    ('E' ∈ x.take k → 'A' ∈ x.take k) ∧ ('M' ∈ x.take k → 'E' ∈ x.take k) ∧
    ('[' ∈ x.take k → 'z' ∈ x.take k) := by
  let p := project (x.take k).eraseDups outgoing
  let q := project ((x.drop k).removeAll (x.take k)).eraseDups outgoing
  have eq : p ++ q = ['A','E','z','M','['] := by
    have fact := firstOrder h
    conv at fact => lhs; arg 1; arg 1; rw [←List.take_append_drop k x]
    rw [List.eraseDups_append,project,List.filter_append] at fact
    exact fact
  have claim : ∀ n ∈ List.range 6,
      let f := ['A','E','z','M','['].take n
      ('E' ∈ f → 'A' ∈ f) ∧ ('M' ∈ f → 'E' ∈ f) ∧ ('[' ∈ f → 'z' ∈ f) := by decide +kernel
  have le : p.length < 6 := by
    have t := congrArg List.length eq
    simp only [List.length_append,List.length_cons,List.length_nil] at t
    omega
  have c := claim _ (List.mem_range.mpr le)
  simp only [←eq,List.take_left] at c
  have fromP (z : Char) (hz : z ∈ p) : z ∈ x.take k :=
    List.mem_eraseDups.mp (List.mem_filter.mp hz).1
  have toP (z : Char) (hz : z ∈ x.take k) (ho : outgoing.contains z) : z ∈ p :=
    List.mem_filter.mpr ⟨List.mem_eraseDups.mpr hz,ho⟩
  exact ⟨fun e => fromP _ (c.1 (toP _ e (by decide +kernel))),
    fun m => fromP _ (c.2.1 (toP _ m (by decide +kernel))),
    fun b => fromP _ (c.2.2 (toP _ b (by decide +kernel)))⟩

theorem getAt {x : Word} {i : Nat} {c : Char} (hi : i < x.length) (e : x.getD i ' ' = c) :
    x[i] = c := by
  simpa [List.getD_eq_getElem?_getD,hi] using e

theorem earlierThan {x : Word} {i : Nat} {c : Char}
    (hi : i < x.length) (e : x.getD i ' ' = c) (cnt : x.count c = 1) :
    c ∉ x.take i := by
  have eq := List.take_append_drop i x
  rw [List.drop_eq_getElem_cons hi,getAt hi e] at eq
  rw [←eq,List.count_append,List.count_cons_self] at cnt
  exact List.not_mem_of_count_eq_zero (by omega)

theorem sandwich {x : Word} {i j : Nat} (h : reduced x.eraseDups outgoing = outgoing)
    (cnt : x.count 'E' = 1) (hi : i < x.length) (hj : j < x.length)
    (e : x.getD i ' ' = 'E') (m : x.getD j ' ' = 'M') :
    'A' ∈ x.take i ∧ 0 < i ∧ i < j := by
  have lhs := (partialOrder h (i+1)).1
  have rhs := (partialOrder h (j+1)).2.1
  rw [List.take_succ_eq_append_getElem hi,getAt hi e] at lhs
  rw [List.take_succ_eq_append_getElem hj,getAt hj m] at rhs
  have a : 'A' ∈ x.take i := by simpa using lhs (by simp)
  have b : 'E' ∈ x.take j := by simpa using rhs (by simp)
  refine ⟨a,?_,?_⟩
  · cases i with
    | zero => simp at a
    | succ => omega
  · apply Nat.lt_of_not_ge
    intro bad
    exact earlierThan hi e cnt ((List.take_sublist_take_left bad).subset b)

end Zodiac.Ends
