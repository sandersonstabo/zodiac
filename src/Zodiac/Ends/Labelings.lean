import Zodiac.Ends.Distinct

namespace Zodiac.Ends

open Rotation Marginal Counting

def possible := ((near incoming).flatMap (inserts '0')).flatMap (inserts '[')
def winners := possible.filter succeeds
def correct (s : Word) := (s.erase '[').erase '0' == incoming

theorem complete (s : Word) (h : legal s) (k : follows s) : s ∈ possible := by
  have left : '[' ∈ s := total h (by decide +kernel)
  have other : '0' ∈ s.erase '[' :=
    h.2.1.mem_erase_iff.mpr ⟨by decide +kernel,total h (by decide +kernel)⟩
  unfold follows at k
  rw [←stripped h] at k
  exact List.mem_flatMap.mpr ⟨_,List.mem_flatMap.mpr ⟨_,k,reinsert '0' _ other⟩,reinsert '[' _ left⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 9500000

theorem possibleGood : ∀ s ∈ possible, legal s ∧ follows s := by
  intro s hs
  obtain ⟨u,hu,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨t,ht,hu⟩ := List.mem_flatMap.mp hu
  have base : ∀ t ∈ near incoming, selection initial 8 ('['::'0'::t) := by
    unfold selection
    decide +kernel
  obtain ⟨sub,nd,len⟩ := base _ ht
  obtain ⟨outer,inner⟩ := List.nodup_cons.mp nd
  have i := inserted _ _ _ (List.nodup_cons.mp inner).1 hu
  have pu : u.Perm ('0'::t) := i.1 ▸ List.perm_cons_erase i.2
  have j := inserted _ _ _ (mt (@List.Perm.subset _ _ _ pu '[') outer) hs
  have ps : s.Perm ('['::u) := j.1 ▸ List.perm_cons_erase j.2
  have both := ps.trans (List.Perm.cons '[' pu)
  have ok : legal s := ⟨both.subset.trans sub,both.symm.nodup nd,both.length_eq.trans len⟩
  refine ⟨ok,?_⟩
  rw [follows,←stripped ok,j.1,i.1]
  exact ht

theorem distinct : possible.Nodup := by
  exact grouped _ _ (grouped _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem represented (s : Word) : s ∈ possible ↔ legal s ∧ follows s :=
  ⟨possibleGood s,fun h => complete s h.1 h.2⟩

theorem qualified (s : Word) : s ∈ winners ↔ agreement s := by
  rw [winners,List.mem_filter,represented,agreement,and_assoc]

theorem valid (s : Word) : s ∈ winners.filter correct ↔ exactPair s := by
  rw [List.mem_filter,qualified,exactPair]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨h,(stripped h.1).symm.trans (eq_of_beq k)⟩
  · rintro ⟨h,k⟩
    exact ⟨h,by rw [correct,stripped h.1,k]; simp⟩

theorem labelings : Labelings := by
  have nd : initial.Nodup := by decide +kernel
  have win : winners.Nodup := distinct.filter succeeds
  refine ⟨selectionCount initial initial nd nd,⟨possible,distinct,by decide +kernel,represented⟩,
    ⟨winners,win,by decide +kernel,qualified⟩,⟨_,win.filter correct,by decide +kernel,valid⟩,
    ⟨_,win.filter fixed,by decide +kernel,?_⟩,?_,by decide +kernel⟩
  · intro s
    rw [List.mem_filter,qualified]
  · intro s
    have single : winners.filter profile = [initial] := by decide +kernel
    rw [←qualified,←List.mem_filter,single,List.mem_singleton]

end Zodiac.Ends
