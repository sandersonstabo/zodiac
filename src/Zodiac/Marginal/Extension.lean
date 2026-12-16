import Zodiac.Marginal.Stencil
import Zodiac.Marginal.RepairCount
import Zodiac.Emission.Product

namespace Zodiac.Marginal

open Rotation Counting Emission

theorem linkTest : LinkTest := by
  intro v w
  constructor
  · rintro ⟨k,eq,rfl⟩
    have hv : extract k = v :=
      blockParameterization.2.2 _ _ ((blockParameterization.2.1 k).trans eq)
    exact ⟨⟨k,rfl⟩,by rw [←hv]; rfl⟩
  · rintro ⟨⟨k,rfl⟩,eq⟩
    change [v.hook,v.right.b,v.right.c,v.e,v.left.a] =
      [k '[',k 'A',k 'M',k 'E',k 'z'] at eq
    simp only [List.cons.injEq] at eq
    let j : Key Char := fun c => if c ∈ z13 then v.key c else k c
    refine ⟨j,(List.map_congr_left ?_).trans (blockParameterization.1 v).2,List.map_congr_left ?_⟩
    · intro a ha
      exact ite_eq_left ha
    · intro a ha
      by_cases h : a ∈ z13
      · have common : ∀ a ∈ z32, a ∈ z13 → a ∈ "[AMEz".toList := by decide +kernel
        have hs := common a ha h
        change a ∈ ['[','A','M','E','z'] at hs
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
        simp only [j,ite_eq_left h]
        rcases hs with rfl|rfl|rfl|rfl|rfl <;> simp [PairChoice.key,eq]
      · exact ite_eq_right h

theorem determines : Determines := by
  intro a b ha hb same
  obtain ⟨_,aa,ab,ac,_,_⟩ := repairSites a ha.1 ha.2.2
  obtain ⟨_,ba,bb,bc,_,_⟩ := repairSites b hb.1 hb.2.2
  apply blockParameterization.2.2
  simp only [stencil,PairChoice.plain,List.cons.injEq] at *
  grind

def signature (s : Word) : Word := [9,0,7,1,3].map fun i => s[i]?.getD ' '

theorem possibilities : Possibilities := by
  have prior : Size (fun w => ∃ v, proper v ∧ v.plain = w) 15960 := countRepairs
  have all := prior.image signature (by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ same
    exact congrArg PairChoice.plain (determines a b ha hb same))
  apply all.transport
  intro w
  constructor
  · rintro ⟨_,⟨v,h,rfl⟩,rfl⟩
    exact ⟨v,h,rfl⟩
  · rintro ⟨v,h,rfl⟩
    exact ⟨v.plain,⟨v,h,rfl⟩,rfl⟩

theorem uniqueExtension : UniqueExtension := by
  intro w a b ha hb ga gb
  have same := ((linkTest a w).mp ga).2.trans ((linkTest b w).mp gb).2.symm
  exact congrArg PairChoice.plain (determines a b ha hb same)

theorem slotCounts : SlotCounts := by
  intro m i used hi nd bound
  constructor
  · have h : (pinned m i).Bounded := by
      simp [Wheel.Bounded,pinned,hi]
      omega
    exact wheelCount _ h
  · have all : Size (fun d => d < m) m :=
      ⟨List.range m,List.nodup_range,List.length_range,fun _ => List.mem_range⟩
    have taken : Size (fun d => d ∈ used) used.length :=
      ⟨used,nd,rfl,fun _ => Iff.rfl⟩
    apply (all.diff taken bound).transport
    intro d
    simp only [Wheel.legal,missed]
    by_cases h : d < m <;> simp [h,Nat.mod_eq_of_lt]

end Zodiac.Marginal
