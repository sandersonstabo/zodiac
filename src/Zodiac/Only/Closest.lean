import Zodiac.Only.Statements

namespace Zodiac.Only

open Rotation Clues Partial Covering Turns

theorem nearest : Nearest := by
  intro k
  have printed : z13 = ['A','E','N','z','0','K','0','M','0','[','N','A','M'] := by decide +kernel
  have trial : "IAMNOTONLYMAN".toList = ['I','A','M','N','O','T','O','N','L','Y','M','A','N'] :=
    by decide +kernel
  simp only [mismatches,target,printed,trial,List.zip_cons_cons,List.zip_nil_left,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Matches,form,List.forall_mem_cons]
  have ai : 'A' ≠ 'I' := by decide +kernel
  have ol : 'O' ≠ 'L' := by decide +kernel
  have pair : 1 ≤ (if k 'A' = 'I' then 0 else 1) + (if k 'A' = 'A' then 0 else 1) ∧
      ((if k 'A' = 'I' then 0 else 1) + (if k 'A' = 'A' then 0 else 1) = 1 ↔
        k 'A' = 'A' ∨ k 'A' = 'I') := by grind
  have triple : 1 ≤ (if k '0' = 'O' then 0 else 2) + (if k '0' = 'L' then 0 else 1) ∧
      ((if k '0' = 'O' then 0 else 2) + (if k '0' = 'L' then 0 else 1) = 1 ↔ k '0' = 'O') := by grind
  have twice : (if k '0' = 'O' then 0 else 2) = 2 * (if k '0' = 'O' then 0 else 1) := by split <;> decide +kernel
  constructor
  · omega
  constructor
  · intro h
    have a := pair.2.mp (by omega)
    have o := triple.2.mp (by omega)
    have must (s l : Char) (h : (if k s = l then 0 else 1 : Nat) = 0) : k s = l := by simpa using h
    have e := must 'E' 'A' (by omega)
    have n := must 'N' 'M' (by omega)
    have z := must 'z' 'N' (by omega)
    have t := must 'K' 'T' (by omega)
    have m := must 'M' 'N' (by omega)
    have y := must '[' 'Y' (by omega)
    simp [e,n,z,t,m,y,o,a]
  rintro (h|h) <;> obtain ⟨a,e,n,z,o,t,m,y,_⟩ := h <;>
    simp [a,e,n,z,o,t,m,y]

theorem keys {k : Key Char} {a : Char} (h : Matches k (form a)) :
    k 'A' = a ∧ k 'E' = 'A' ∧ k 'N' = 'M' ∧ k 'z' = 'N' ∧ k '0' = 'O' ∧
      k 'K' = 'T' ∧ k 'M' = 'N' ∧ k '[' = 'Y' := by
  simpa [Matches,form] using h

end Zodiac.Only
