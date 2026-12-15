import Zodiac.Narrow.Cases

namespace Zodiac.Narrow

open Rotation Catalog Clues Partial Multiplicity

variable {b n k : Char}

theorem limits : third.Nodup ∧ sixth.Nodup ∧ spare.Nodup := by decide +kernel

theorem domainsOf (ok : Compatible (pin b n k))
    (hb : b ∈ alphabet) (hn : n ∈ alphabet) (hk : k ∈ alphabet) :
    b ∈ spare ∧ n ∈ third.erase b ∧ k ∈ sixth.erase b := by
  have check (a : Char) (ha : a ∈ alphabet) : Permit a (b == a) (n == a) (k == a) := by
    apply (classes a ha _ _ _).mp
    rw [← evaluate]
    exact (classification.2.2.2 _ (fiberSubset _ _ _ _)).2.mp (ok a)
  obtain ⟨inSpare,notN,notK⟩ := (check b hb).1 (by simp)
  have atN := (check n hn).2.1 (by simp)
  have atK := (check k hk).2.2 (by simp)
  exact ⟨inSpare,limits.1.mem_erase_iff.mpr ⟨by simpa using notN,atN⟩,
    limits.2.1.mem_erase_iff.mpr ⟨by simpa using notK,atK⟩⟩

theorem permits (hb : b ∈ spare) (hn : n ∈ third.erase b) (hk : k ∈ sixth.erase b) :
    Realized (pin b n k) := by
  obtain ⟨neN,atN⟩ := limits.1.mem_erase_iff.mp hn
  obtain ⟨neK,atK⟩ := limits.2.1.mem_erase_iff.mp hk
  obtain ⟨nd,cover,_,len⟩ := layout b n k
  apply (criterion _ nd cover len).mpr
  intro a
  apply Inside.allowed
  by_cases present : a ∈ alphabet
  · rw [evaluate]
    apply (classes a present _ _ _).mpr
    refine ⟨?_,?_,?_⟩
    · intro eq
      rw [← beq_iff_eq.mp eq]
      simp [hb,neN,neK]
    · intro eq
      rwa [← beq_iff_eq.mp eq]
    intro eq
    rwa [← beq_iff_eq.mp eq]
  have none : fiber (pin b n k) a = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j hj
    apply present
    exact upper (domains.1 hb) (domains.2.1 atN) (domains.2.2.1 atK)
      (value_iff.mpr ⟨j,fiber_iff.mp hj⟩)
  rw [none]
  decide +kernel

theorem display {f : Key Char} (h : Matches f (pin b n k)) : z13.map f = template b n k := by
  have hb : f '0' = b := h ('0',b) (by simp [pin])
  have hn : f 'N' = n := h ('N',n) (by simp [pin])
  have hk : f 'K' = k := h ('K',k) (by simp [pin])
  have unit (i a : Char) (hi : (i,a) ∈ units) : f i = a := h (i,a) (by simp [pin,hi])
  have ha := unit 'A' 'C' (by decide +kernel)
  have he := unit 'E' 'A' (by decide +kernel)
  have hz := unit 'z' 'I' (by decide +kernel)
  have hm := unit 'M' 'H' (by decide +kernel)
  have hh := unit '[' 'N' (by decide +kernel)
  rw [show z13 = ['A','E','N','z','0','K','0','M','0','[','N','A','M'] by decide +kernel]
  simp [ha,he,hz,hm,hh,hb,hn,hk,template]

theorem exactRows : Exact := by
  intro w
  constructor
  · rintro ⟨f,good,unitsOk,caps,rfl⟩
    have placed : Matches f (pin (f '0') (f 'N') (f 'K')) := by
      intro a ha
      simp only [pin,List.mem_cons] at ha
      rcases ha with rfl|rfl|rfl|original
      · rfl
      · rfl
      · rfl
      exact unitsOk _ original
    have ok : Compatible (pin (f '0') (f 'N') (f 'K')) :=
      fun a => reduce good a _ (fun i hi => placed (i,a) (fiber_iff.mp hi))
    obtain ⟨hb,hn,hk⟩ := domainsOf ok (caps _ (by decide +kernel))
      (caps _ (by decide +kernel)) (caps _ (by decide +kernel))
    exact ⟨_,hb,_,hn,_,hk,(display placed).symm⟩
  rintro ⟨b,hb,n,hn,k,hk,rfl⟩
  obtain ⟨f,good,placed,other⟩ := permits hb hn hk
  refine ⟨f,good,(fun i hi => placed i (by simp [pin,hi])),?_,display placed⟩
  intro i _
  by_cases present : i ∈ signs (pin b n k)
  · obtain ⟨v,hv⟩ := sign_iff.mp present
    rw [show f i = v from placed _ hv]
    exact upper (domains.1 hb) (domains.2.1 (List.mem_of_mem_erase hn))
      (domains.2.2.1 (List.mem_of_mem_erase hk)) (value_iff.mpr ⟨i,hv⟩)
  exact other _ present

end Zodiac.Narrow
