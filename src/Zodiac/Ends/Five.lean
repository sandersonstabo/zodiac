import Zodiac.Ends.Connection

namespace Zodiac.Ends

open Rotation

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem fixedEdges {x : Word} {r : Nat} (h : lines x r) :
    r = 6 ∧ firstLast x ∧ x.getD 3 ' ' = 'z' ∧ x.getD 10 ' ' = '[' ∧
    project x.eraseDups before ≠ incoming := by
  obtain ⟨hp,hr,eq,short,full⟩ := h
  have all := seenAll (Nat.le_of_eq eq.symm)
  have e : x.getD ((21+r)%13) ' ' = 'E' := eq_of_beq (all (26,'E') (by decide +kernel))
  have m : x.getD ((6+r)%13) ' ' = 'M' := eq_of_beq (all (9,'M') (by decide +kernel))
  have len : x.length = 13 := hp.length_eq
  have cnt : x.count 'E' = 1 := (hp.count_eq 'E').trans (by decide +kernel)
  have ke : (21+r)%13 < x.length := by rw [len]; omega
  have km : (6+r)%13 < x.length := by rw [len]; omega
  obtain ⟨first,l,u⟩ := sandwich short cnt ke km e m
  have chosen : ∀ t ∈ List.range 13, 0 < (21+t)%13 → (21+t)%13 < (6+t)%13 → t = 6 :=
    by decide +kernel
  obtain rfl := chosen _ hr l u
  have z : x.getD 3 ' ' = 'z' := eq_of_beq (all (28,'z') (by decide +kernel))
  have v : x.getD 10 ' ' = '[' := eq_of_beq (all (7,'[') (by decide +kernel))
  have a : x.getD 11 ' ' = 'A' := eq_of_beq (all (8,'A') (by decide +kernel))
  change x.getD 1 ' ' = 'E' at e
  change x.getD 12 ' ' = 'M' at m
  refine ⟨rfl,⟨?_,?_⟩,z,v,fun hist => blocked _ ⟨hp,hist,full⟩ _ hr
    ⟨all _ (by decide +kernel),all _ (by decide +kernel)⟩⟩
  · have one : x.take 1 = ['A'] := by
      cases x with
      | nil => contradiction
      | cons c cs => simpa [eq_comm] using first
    rw [show 2 = 1+1 from rfl,List.take_succ_eq_append_getElem (by omega),one,getAt (by omega) e]
    rfl
  · rw [List.drop_eq_getElem_cons (by omega),getAt (by omega) a,
      List.drop_eq_getElem_cons (by omega),getAt (by omega) m,List.drop_eq_nil_of_le (by omega)]
    rfl

theorem small : ∀ s ∈ pieces, (filled s).getD 10 ' ' = '[' →
    (filled s).eraseDups.drop 6 = "M[".toList → filled s ∈ fiveTexts := by decide +kernel

theorem fiveExact : Five := by
  have any (x : Word) : centered x ∧ (∃ r, lines x r) ↔ x ∈ fiveTexts := by
    constructor
    · rintro ⟨zero,r,h⟩
      obtain ⟨_,result,z,hook,_⟩ := fixedEdges h
      have perm := h.1
      have len : x.length = 13 := perm.length_eq
      have tail := forced _ (inputOrder perm) (starts result) h.2.2.2.2
      have eq := placeFive len result z zero
      rw [←eq] at perm tail hook
      rw [←eq]
      exact small _ (pieceOrder rfl perm) hook tail
    · intro mem
      have examples : ∀ y ∈ fiveTexts, centered y ∧ lines y 6 := by
        unfold centered lines
        decide +kernel
      exact ⟨(examples _ mem).1,6,(examples _ mem).2⟩
  refine ⟨fun _ _ => fixedEdges,any,?_⟩
  intro x
  rw [←and_assoc,any x]
  have check : ∀ y ∈ fiveTexts, follows y.eraseDups ↔ y ∈ nearTexts := by
    unfold follows
    decide +kernel
  have sub : nearTexts ⊆ fiveTexts := List.drop_subset 2 fiveTexts
  exact ⟨fun h => (check _ h.1).mp h.2,fun h => ⟨sub h,(check _ (sub h)).mpr h⟩⟩

end Zodiac.Ends
