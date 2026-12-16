import Zodiac.Covering.Transfer

namespace Zodiac.Covering

open Rotation Catalog Clues Partial Multiplicity

abbrev Example := Spot × Word

def examples : List Example :=
  [((17,11),"FDGCBSJS"),((14,21),"FDGHBCJC"),((15,27),"FICCBDGR"),
   ((15,26),"FNHHBDGR"),((15,25),"FCEEBDGR"),((15,7),"CRFABSHN"),
   ((15,24),"HHFSBDGR"),((10,17),"FDGIBSRA"),((15,23),"EEFRBDGA"),
   ((12,19),"FCGHBSJS"),((18,12),"FDGHBSJS"),((23,3),"SAFSBRGS"),
   ((21,3),"SSFRBAGS"),((24,8),"NIFNBRCI"),((23,4),"SAFSBRGE"),
   ((10,23),"EEFDBIRA"),((10,24),"HHFSBDRA"),((21,4),"SSFRBAGE"),
   ((22,8),"NNFRBDCI"),((10,25),"FCEEBDRA"),((10,26),"FNHHBDRA"),
   ((10,27),"FICCBDRA")].map fun (p,s) => (p,s.toList)

def sample (t : Example) : Key Char :=
  fun i => ((inner.zip t.2).lookup i).getD 'A'

def fits (k : Key Char) (m : Mask) : Bool :=
  (shared m).all (fun p => k p.1 == p.2) &&
  units.all fun a => accepts (bits (group k a) ||| bits (fiber m a))

theorem fits_iff {k : Key Char} {m : Mask} :
    fits k m = true ↔ Supports k m := by
  simp only [fits,Supports,Agrees,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,
    shared,List.mem_filter,List.contains_iff_mem,← appendBits,accepts_iff,and_imp]

def admissibleExample (t : Example) :=
  basis.contains t.1 &&
    inner.all (fun i => alphabet.contains (sample t i)) &&
    alphabet.all (fun a => accepts (bits (group (sample t) a))) &&
    fits (sample t) (pins t.1)

theorem certified {t : Example} (test : admissibleExample t) :
    t.1 ∈ spots ∧ Works (sample t) t.1 := by
  simp only [admissibleExample,Bool.and_eq_true,List.contains_iff_mem,
    List.all_eq_true,accepts_iff,fits_iff] at test
  obtain ⟨⟨⟨member,upper⟩,groups⟩,yes⟩ := test
  have valid : Sound (sample t) := by
    refine ⟨upper,?_⟩
    intro a
    by_cases seen : a ∈ alphabet
    · exact groups a seen
    have empty : group (sample t) a = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi
      obtain ⟨hi,eq⟩ := group_iff.mp hi
      exact seen (eq ▸ upper i hi)
    rw [empty]
    decide +kernel
  exact ⟨complete.2.2.2.1 member,extend (readyBasis _ member) valid yes⟩

def supported (p : Spot) : List Example :=
  if possible p then examples.filter fun t => fits (sample t) (pins p) else []

theorem recorded {t : Example} (h : t ∈ examples) {p : Spot} (valid : Works (sample t) p) :
    t ∈ supported p := by
  obtain ⟨_,yes,ok⟩ := ready valid
  simp [supported,ok,h,fits_iff,yes]

set_option maxRecDepth 8192
set_option maxHeartbeats 80000000

theorem separate : examples.length = 22 ∧ examples.Nodup ∧ examples.all admissibleExample = true :=
  by decide +kernel

end Zodiac.Covering
