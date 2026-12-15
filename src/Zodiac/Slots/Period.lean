import Zodiac.Slots.Statements
import Zodiac.Rotation.Exclusions

namespace Zodiac.Slots

open Rotation

theorem bounded : Bounded := by
  intro x y
  constructor
  · rintro ⟨c,nd,hx,hy⟩
    let p := fun a => (x ++ y).contains a
    have eqx : x.filter p = x := List.filter_eq_self.mpr fun a ha => by simp [p, ha]
    have eqy : y.filter p = y := List.filter_eq_self.mpr fun a ha => by simp [p, ha]
    have sub : c.filter p ⊆ x ++ y := by
      intro a ha
      simpa [p] using (List.mem_filter.mp ha).2
    have nd' : (c.filter p).Nodup := List.filter_sublist.nodup nd
    refine ⟨c.filter p, nd', sub, ?_, ?_, ?_⟩
    · simpa using nd'.length_le_of_subset sub
    · simpa only [eqx] using filter_fragment p hx
    · simpa only [eqy] using filter_fragment p hy
  · rintro ⟨c,nd,_,_,hx,hy⟩
    exact ⟨c,nd,hx,hy⟩

theorem twoFragments : TwoFragments := by
  constructor
  · refine ⟨['A','B','C','D'], by decide, ⟨1, [], ['D'], rfl⟩, ⟨2, ['A','B'], ['B','C','D'], rfl⟩⟩
  · intro c hx hy
    have sub : ['A','B','C','D'] ⊆ c := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact mem_fragment hx (by decide)
      · exact mem_fragment hx (by decide)
      · exact mem_fragment hx (by decide)
      · exact mem_fragment hy (by decide)
    exact (by decide : ['A','B','C','D'].Nodup).length_le_of_subset sub

theorem copiesLength (c : Word) (n : Nat) : (copies c n).length = n * c.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    change (copies c (n+1)).length = _
    rw [show copies c (n+1) = c ++ copies c n by simp [copies, List.replicate_succ],
      List.length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem markAt {w : Word} {i : Nat} (hi : i < w.length) : mark w i = w[i] := by
  simp [mark, List.getElem?_eq_getElem hi]

theorem copiesMark (c : Word) (n i : Nat) (hi : i < (copies c n).length) :
    mark (copies c n) i = mark c (i % c.length) := by
  induction n generalizing i with
  | zero => simp [copies] at hi
  | succ n ih =>
    rw [show copies c (n+1) = c ++ copies c n by simp [copies, List.replicate_succ]] at hi ⊢
    by_cases h : i < c.length
    · rw [markAt hi, List.getElem_append_left h, Nat.mod_eq_of_lt h, markAt h]
    · have le : c.length ≤ i := by omega
      have bound : i - c.length < (copies c n).length := by
        rw [List.length_append] at hi
        omega
      have eq : (i - c.length) % c.length = i % c.length := by
        rw [← Nat.add_mod_right (i - c.length) c.length, Nat.sub_add_cancel le]
      rw [markAt hi, List.getElem_append_right le, ← markAt bound, ih _ bound, eq]

end Zodiac.Slots
