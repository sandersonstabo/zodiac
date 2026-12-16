import Zodiac.Sites.Conflict

namespace Zodiac.Sites

open Rotation Clues Covering Partial

structure Witness where
  site : Nat
  text : String
  place : Spot
  deriving DecidableEq

def goodKey (k : Key Char) :=
  inner.all (fun i => alphabet.contains (k i)) && alphabet.all (fun a => accepts (bits (Covering.group k a)))

def tested (op : Edit) (x : Witness) :=
  let k := Placement.decode x.text
  let m := (demands op x.site x.place).eraseDups
  z13.map k == x.text.toList && goodKey k && (places op x.site).contains x.place &&
    decide (Given m) && fits k m && alone k op x.site &&
    basis.all (fun p => !(fits k (pins p))) &&
    ((forced op).contains x.site || !("AN0M".toList.map k).contains (value x.site))

theorem good {k : Key Char} (h : goodKey k) : Sound k := by
  simp only [goodKey,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,accepts_iff] at h
  refine ⟨h.1,?_⟩
  intro a
  by_cases seen : a ∈ alphabet
  · exact h.2 a seen
  have empty : Covering.group k a = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨hi,eq⟩ := group_iff.mp hi
    exact seen (eq ▸ h.1 _ hi)
  rw [empty]
  decide +kernel

theorem witness {op : Edit} {x : Witness} (h : tested op x) :
    let k := Placement.decode x.text
    z13.map k = x.text.toList ∧ Required k op x.site ∧
      (x.site ∈ forced op ∨ value x.site ∉ "AN0M".toList.map k) := by
  simp only [tested,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,
    decide_eq_true_eq,fits_iff,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨text,hk⟩,mem⟩,given⟩,ok⟩,unique⟩,none⟩,absent⟩ := h
  obtain ⟨j,eq,valid,cycles,upper⟩ := realize given (good hk) ok
  refine ⟨text,⟨⟨x.place,mem,j,eq,fun q hq => valid q (List.mem_eraseDups.mpr hq),cycles,upper⟩,
    ?_,single unique⟩,by simpa using absent⟩
  intro exactSpelling
  obtain ⟨p,hp,works⟩ := complete.2.2.2.2 _ exactSpelling
  have clash := List.all_eq_true.mp none p hp
  simp [fits_iff.mpr (ready works).2.1] at clash

end Zodiac.Sites
