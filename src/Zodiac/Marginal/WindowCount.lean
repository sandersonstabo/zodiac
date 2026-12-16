import Zodiac.Marginal.Rooms

namespace Zodiac.Marginal.Coincidence

open Rotation Counting Distance

def part (t w : Word) := ∃ v, injective v ∧ triples v = t ∧ v.plain = w

def assemble (a n o : Char) : Word → Word
  | [e,z,k,m,h] => [a,e,n,z,o,k,o,m,o,h,n,a,m]
  | _ => []

def readOther (w : Word) := [1,3,5,7,9].map fun i => w[i]?.getD ' '

theorem splitChoice (v : PairChoice) :
    injective v ↔ selection Partial.alphabet 3 (triples v) ∧
      selection (available (triples v)) 5 (other v) := by
  rw [injective,keyIff]
  have mem (x : Char) : x ∈ available (triples v) ↔ x ∈ Partial.alphabet ∧ x ∉ triples v := by
    simp [available]
  simp only [selection,subsetExpand,mem,other,PairChoice.plain,List.nil_subset]
  simp only [triples,subsetExpand,List.length_cons,List.length_nil,List.nodup_cons,List.nodup_nil,
    List.mem_cons,List.not_mem_nil,List.nil_subset]
  grind

theorem partCount (s : Word) (hs : selection Partial.alphabet 3 s) :
    Size (part s) (falling 23 5) := by
  have az : Partial.alphabet.Nodup := by decide +kernel
  have len : (available s).length = 23 := by
    rw [available,Board.removeSize az hs.2.1 hs.1,hs.2.2]
    rfl
  have count := selectionCount "EzKM[".toList (available s) (by decide +kernel) (az.filter _)
  rw [len] at count
  have split : ∃ a n o, s = [a,n,o] := by
    have ok := hs.2.2
    match s with
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at ok
    | [a,n,o] => exact ⟨a,n,o,rfl⟩
  obtain ⟨a,n,o,rfl⟩ := split
  have five (u : Word) (hu : selection (available [a,n,o]) 5 u) :
      ∃ e z k m h, u = [e,z,k,m,h] := by
    have ok := hu.2.2
    match u with
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at ok
    | [e,z,k,m,h] => exact ⟨e,z,k,m,h,rfl⟩
  have recover (u : Word) (hu : selection (available [a,n,o]) 5 u) :
      readOther (assemble a n o u) = u := by
    obtain ⟨e,z,k,m,h,rfl⟩ := five u hu
    rfl
  have candidate := count.image (assemble a n o) (by
    intro u hu v hv eq
    rw [←recover u hu,eq,recover v hv])
  apply candidate.transport
  intro w
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨e,z,k,m,h,rfl⟩ := five u hu
    exact ⟨⟨⟨z,o,k⟩,⟨n,a,m⟩,e,h⟩,(splitChoice _).mpr ⟨hs,hu⟩,rfl,rfl⟩
  · rintro ⟨v,ok,sg,rfl⟩
    have hm := ((splitChoice _).mp ok).2
    rw [sg] at hm
    refine ⟨other v,hm,?_⟩
    simp only [triples,List.cons.injEq] at sg
    simp only [other,assemble,PairChoice.plain]
    grind

theorem formula : Formula := by
  intro c hc
  have az : Partial.alphabet.Nodup := by decide +kernel
  have pool : Size (selection (eligible c) 3) (falling (eligible c).length 3) :=
    selectionCount ['A','N','0'] _ (by decide +kernel) (az.filter _)
  have localCount (s : Word) (h : selection (eligible c) 3 s) :
      Size (part s) (falling 23 5) :=
    partCount s ⟨fun _ ha => (List.mem_filter.mp (h.1 ha)).1,h.2⟩
  have unique : ∀ a, selection (eligible c) 3 a → ∀ b, selection (eligible c) 3 b →
      ∀ w, part a w → part b w → a = b := by
    rintro a _ b _ w ⟨u,_,rfl,rfl⟩ ⟨v,_,rfl,e⟩
    rw [blockParameterization.2.2 _ _ e]
  apply (Profiles.fiber pool part localCount unique).transport
  intro w
  constructor
  · rintro ⟨_,hs,v,h,rfl,rfl⟩
    exact ⟨v,h,(equivalence c hc v h).mpr hs.1,rfl⟩
  · rintro ⟨v,h,ok,rfl⟩
    exact ⟨triples v,⟨(equivalence c hc v h).mp ok,((splitChoice v).mp h).1.2⟩,v,h,rfl,rfl⟩

end Zodiac.Marginal.Coincidence
