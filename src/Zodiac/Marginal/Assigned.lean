import Zodiac.Marginal.Rack

namespace Zodiac.Marginal.Coincidence

open Rotation Counting Distance

def assigned (v : PairChoice) (w : Deal) (k : Key Char) :=
  board.map k = used v ++ w.map Prod.fst

def Reading : Prop :=
  ∀ c, adequate c → ∀ v, injective v → ∀ w, draws (remains c v) 24 w →
    (∃ k, assigned v w k) ∧
    ∀ k, assigned v w k → z13.map k = v.plain ∧ room c board k ∧
      (overlap k ↔ starts (remains c v) (triples v) 21 w)

theorem render (xs ys : Word) (h : xs.Nodup) (len : xs.length = ys.length) :
    ∃ k : Key Char, xs.map k = ys := by
  induction xs generalizing ys with
  | nil => exact ⟨id,(List.length_eq_zero_iff.mp len.symm).symm⟩
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      obtain ⟨no,nd⟩ := List.nodup_cons.mp h
      obtain ⟨k,ok⟩ := ih ys nd (Nat.succ.inj len)
      let g := fun x => if x = a then b else k x
      have onTail : ∀ x ∈ xs, g x = k x :=
        fun x hx => ite_eq_right (by rintro rfl; contradiction)
      refine ⟨g,?_⟩
      rw [List.map_cons,List.map_congr_left onTail,ok]
      simp [g]

theorem allowance (c : Stock) (v : PairChoice) (w : Deal) (hw : draws (remains c v) 24 w)
    (a : Char) : (w.map Prod.fst).count a ≤ free c v a := by
  by_cases ha : a ∈ Partial.alphabet
  · obtain ⟨xs,_,len,eq⟩ := byLetter c v a ha
    rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter,← len]
    apply List.Nodup.length_le_of_subset (List.filter_sublist.nodup hw.2.1)
    intro s hs
    obtain ⟨seen,lab⟩ := List.mem_filter.mp hs
    exact (eq s).mpr ⟨hw.1 s seen,eq_of_beq lab⟩
  have no : a ∉ w.map Prod.fst := by
    intro h
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    exact ha (hw.1 _ hs).1
  rw [List.count_eq_zero_of_not_mem no]
  exact Nat.zero_le _

theorem reading : Reading := by
  intro c hc v hv w hw
  constructor
  · exact render _ _ locations.1 (by rw [locations.2.1,List.length_append,used,
      List.length_map,List.length_map,hw.2.2]; rfl)
  intro k hk
  have all := hk
  unfold assigned board fixed used at hk
  rw [List.append_assoc,List.map_append] at hk
  have h := List.append_inj_left hk (by simp)
  have sub : z13 ⊆ short := by decide +kernel
  have agree (a : Char) (ha : a ∈ z13) := List.map_inj_left.mp h a (sub ha)
  refine ⟨(List.map_congr_left agree).trans (blockParameterization.1 v).2,?_,?_⟩
  · rw [room,all]
    constructor
    · intro a ha
      rcases List.mem_append.mp ha with already|other
      · exact inside v hv already
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp other
      exact (hw.1 _ hs).1
    intro a
    have nd : (used v).Nodup := (keyIff v).mp hv.1
    have limit : (used v).count a ≤ c a := by
      by_cases ha : a ∈ Partial.alphabet
      · exact Nat.le_trans (List.nodup_iff_count.mp nd _) (hc.2 a ha)
      rw [List.count_eq_zero_of_not_mem (fun bad => ha (inside v hv bad))]
      exact Nat.zero_le _
    rw [List.count_append]
    have bound := allowance c v w hw a
    unfold free at bound
    omega
  · have letters : (w.take 3).map Prod.fst = [k 'C',k 'L',k 'P'] := by
      rw [List.map_take,← List.append_inj_right hk (by simp)]
      rfl
    rw [locations.2.2.2.2 k,agree 'A' (by decide +kernel),agree 'N' (by decide +kernel),
      agree '0' (by decide +kernel),starts,show (triples v).length = 3 from rfl,
      and_iff_right (show draws (remains c v) (3+21) w from hw)]
    change v.right.b = k 'C' ∧ v.right.a = k 'L' ∧ v.left.b = k 'P' ↔
      (w.take 3).map Prod.fst = [v.right.b,v.right.a,v.left.b]
    rw [letters]
    simp [eq_comm]

end Zodiac.Marginal.Coincidence
