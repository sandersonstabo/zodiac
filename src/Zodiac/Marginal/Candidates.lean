import Zodiac.Marginal.Edits
import Zodiac.Marginal.AnchorRepair
import Zodiac.Distance.Labels

namespace Zodiac.Marginal

open Rotation Counting Distance

theorem keyIff (v : PairChoice) : SimpleOn z13 v.key ↔
    [v.right.b,v.e,v.right.a,v.left.a,v.left.b,v.left.c,v.right.c,v.hook].Nodup := by
  constructor
  · intro h
    have sub : "AENz0KM[".toList ⊆ z13 := by decide +kernel
    exact ndMap (f := v.key) (xs := "AENz0KM[".toList) (by decide +kernel)
      (fun a ha b hb => h a (sub ha) b (sub hb))
  · exact simpleKey _ _ _ _ _ _ _ _

theorem subsetExpand (ls bs : List Char) (a : Char) :
    (a :: ls) ⊆ bs ↔ a ∈ bs ∧ ls ⊆ bs := by simp

theorem changedIff (f : Bool) (x e h : Char) :
    proper (changed f x e h) ↔ validTriple [x,e,h] := by
  have signs : 'N' ∈ Partial.alphabet ∧ 'O' ∈ Partial.alphabet ∧ 'T' ∈ Partial.alphabet ∧
    'M' ∈ Partial.alphabet ∧ 'A' ∈ Partial.alphabet := by decide +kernel
  have mem (c : Char) : c ∈ pool ↔ c ∈ Partial.alphabet ∧ c ∉ ['N','O','M','A','T'] := by
    simp only [pool,List.mem_filter,decide_eq_true_eq]
    rfl
  have cost : blockCost (changed f x e h) ≤ 1 := by
    cases f <;> simp [blockCost,changed,mismatch] <;> split <;> omega
  rw [proper,keyIff,and_iff_left cost]
  cases f <;>
    simp only [validTriple,changed,ite_true,ite_false,Bool.false_eq_true,PairChoice.plain,subsetExpand,
      List.nil_subset,mem,List.length_cons,List.length_nil,List.nodup_cons,List.nodup_nil,
      List.mem_cons,List.not_mem_nil] <;> grind

theorem exactRepairs : ExactRepairs := by
  intro v
  constructor
  · intro hv
    obtain ⟨shift,b,c,d,e,_⟩ := repairSites v hv.1 hv.2.2
    by_cases h : v.left.a = 'N'
    · have eq : v = changed false v.right.c v.e v.hook := by
        cases v with
        | mk left right _ _ =>
          cases left
          cases right
          simp only [changed,ite_false,Bool.false_eq_true] at *
          grind
      exact ⟨false,v.right.c,v.e,v.hook,(changedIff ..).mp (eq ▸ hv),eq⟩
    · have t : v.right.c = 'N' := by grind
      have eq : v = changed true v.left.a v.e v.hook := by
        cases v with
        | mk left right _ _ =>
          cases left
          cases right
          simp only [changed,ite_true] at *
          grind
      exact ⟨true,v.left.a,v.e,v.hook,(changedIff ..).mp (eq ▸ hv),eq⟩
  · rintro ⟨f,x,e,h,ok,rfl⟩
    exact (changedIff ..).mpr ok

end Zodiac.Marginal
