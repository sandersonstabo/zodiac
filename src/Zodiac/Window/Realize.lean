import Zodiac.Window.Pairs

namespace Zodiac.Window

open Rotation Runs Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {x v : Word}

variable {o n a : Char} {round : Bool}

theorem longSlots (pad : Bool) (x : Char) (mem : x ∈ long) :
    x ∈ Partial.alphabet ∧
    (sharedSize pad x = 3 ∨ sharedSize pad x = 4) ∧
    sharedSize pad x = small pad x ∧ sharedSize pad x = large pad x := by
  revert x
  cases pad <;> decide +kernel

theorem pickLegal (use : pick pad (signs.map k) round a) :
    option (sharedSize pad) k round a ∧
    sharedSize pad a = small pad a ∧ sharedSize pad a = large pad a := by
  rcases use with ⟨l,no⟩|⟨l,no⟩
  · have table : lone pad ⊆ Partial.alphabet := by cases pad <;> decide +kernel
    obtain ⟨s,t⟩ := (allowed pad a (table l)).2.2.1.mp l
    have eq : sharedSize pad a = 1 := by simp [sharedSize,s,t]
    exact ⟨⟨table l,fun v => no (List.take_subset _ _ v),.inl ⟨eq,no⟩⟩,eq.trans s.symm,eq.trans t.symm⟩
  obtain ⟨mem,slots,h⟩ := longSlots pad _ l
  exact ⟨⟨mem,no,.inr slots⟩,h⟩

theorem buildPairs (b : basic pad extend (signs.map k)) (valid : permitted pad (signs.map k) o n) :
    named pad extend k o n := by
  obtain ⟨hp,hq,hm⟩ := monotone (pad := pad)
  obtain ⟨front,hO,hN,ne⟩ := valid
  obtain ⟨mem,sizes,first⟩ := longSlots pad (k 'A') (front (.head _))
  obtain ⟨opt,om⟩ := pickLegal hO
  have s := simpleOf b.2.1
  have info : arrangements extend k (sharedSize pad) o n ∧ n ∈ Partial.alphabet ∧
      sharedSize pad n = small pad n ∧ sharedSize pad n = large pad n := by
    rcases hN with same|alt
    · have e : n = k 'A' := List.mem_singleton.mp same
      subst n
      exact ⟨joined s opt (by omega) (by omega),mem,first⟩
    obtain ⟨use,more⟩ := pickLegal alt
    exact ⟨unjoined s opt use ne (by omega) (by omega),use.1,more⟩
  obtain ⟨⟨g,covers,c,j,t⟩,z,nm⟩ := info
  have al : [k 'A',o,n] ⊆ Partial.alphabet := by simp [mem,opt.1,z]
  refine deliver hm hp hq hp.1 hq.1 b covers al ?_ c j t
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact first
  · exact om
  exact nm

theorem pairs : Pairs := by
  intro pad extend k o n
  exact ⟨restrictPairs,fun h => buildPairs h.1 h.2⟩

theorem pickIff : (∃ o, pick pad v true o) ↔ ¬ occupied pad v := by
  constructor
  · rintro ⟨a,⟨h,d⟩|⟨h,d⟩⟩ top
    · exact d (top.1 h)
    exact d (top.2 h)
  intro h
  apply Classical.byContradiction
  intro bad
  apply h
  constructor
  · intro a ha
    exact Classical.byContradiction fun lack => bad ⟨a,.inl ⟨ha,lack⟩⟩
  intro a ha
  exact Classical.byContradiction fun lack => bad ⟨a,.inr ⟨ha,lack⟩⟩

theorem realizes (h : strict pad extend (signs.map k)) : fixed pad extend (z13.map k) := by
  obtain ⟨b,first,out⟩ := h
  obtain ⟨o,opt⟩ := pickIff.mpr out
  obtain ⟨l,w,s,t,_⟩ := buildPairs (n := k 'A') b
    ⟨first,opt,.inl (.head _),(prefixFree (pickLegal opt).1.2.1).1⟩
  exact ⟨l,w,s,t⟩

theorem extension : Extension := by
  intro pad extend x
  refine ⟨fixedUpper,?_⟩
  rintro ⟨k,h,rfl⟩
  exact realizes h

end Zodiac.Window
