import Zodiac.Projection.Statements

namespace Zodiac.Projection

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {both : Bool} {b : Char}

def sparePool := "BFGMPUVWY".toList

def areaLeft (pad : Bool) := (useBoth pad).filter (fun v => v != 'C' && v != 'H')
def doubleLeft (both : Bool) := multiple.filter (fun v => !both || v != 'D')

def afterUnit (a : Char) (both : Bool) :=
  let d := if both then 'D' else 'E'
  let next := fun x y : Char => if a = 'S' then x else y
  [next 'O' 'R',next 'L' 'A',next 'R' d,next 'A' 'I',next d 'A',next 'I' 'N',
    next 'A' 'S',next 'N' (if a = 'L' then 'O' else 'L')]

def unassigned (a : Char) (both : Bool) :=
  [a,'E','E','T','C','T','O','I','N','H','E','S'] ++ afterUnit a both

def extras (extend : Bool) (b : Char) : Word := if extend then [] else [b]

def allowance (pad both : Bool) (b : Char) :=
  (if b ∈ areaLeft pad then 1 else 0) + (if b ∈ doubleLeft both then 1 else 0)

theorem spare (n : v.length = 8) : ∃ b ∈ sparePool, b ∉ v := by
  apply Classical.byContradiction
  intro bad
  have sub : sparePool ⊆ v := by
    intro c hc
    exact Classical.byContradiction fun no => bad ⟨c,hc,no⟩
  have low : 9 ≤ v.length := (by decide +kernel : sparePool.Nodup).length_le_of_subset sub
  omega

theorem roomCommon (pad : Bool) : sparePool ⊆ areaLeft pad ∧ sparePool ⊆ Partial.alphabet ∧
    doubleLeft false ⊆ areaLeft pad ∧ useBoth pad ⊆ Partial.alphabet ∧
    (∀ b ∈ sparePool, b ∉ doubleLeft false ∧ b ∉ long ∧ b ≠ 'C') := by
  cases pad <;> decide +kernel

theorem screened (h : rule pad extend both v) :
    v ⊆ areaLeft pad ∧ v.take (leadingCount extend) ⊆ doubleLeft both := by
  constructor
  · intro c hc
    exact List.mem_filter.mpr ⟨h.1.2.2.1 hc,by
      simp only [Bool.and_eq_true,bne_iff_ne]
      exact ⟨by rintro rfl;exact h.2.2.1 hc,by rintro rfl; exact h.2.2.2.1 hc⟩⟩
  intro c hc
  refine List.mem_filter.mpr ⟨h.1.2.2.2 hc,?_⟩
  cases both with
  | false => rfl
  | true =>
    have ne : c ≠ 'D' := by rintro rfl;exact h.2.2.2.2 rfl hc
    simp [ne]

theorem budget (h : rule pad extend both v) (m : b ∈ sparePool) (outside : b ∉ v) (c : Char) :
    (v ++ v.take (leadingCount extend) ++ extras extend b).count c ≤ allowance pad both c := by
  obtain ⟨av,md⟩ := screened h
  rw [List.count_append,List.count_append,Nat.add_right_comm]
  unfold allowance
  apply Nat.add_le_add
  · have nd : (v ++ extras extend b).Nodup := by
      cases extend <;> simp [extras,h.1.2.1,List.nodup_append]
      rintro _ mem rfl
      exact outside mem
    rw [← List.count_append,nd.count]
    split
    · rename_i hc
      have mem : c ∈ areaLeft pad := by
        rcases List.mem_append.mp hc with hv|he
        · exact av hv
        cases extend
        · exact (List.mem_singleton.mp he).symm ▸ (roomCommon pad).1 m
        cases he
      simp [mem]
    exact Nat.zero_le _
  rw [((List.take_sublist (leadingCount extend) v).nodup h.1.2.1).count]
  split
  · rename_i hc
    simp [md hc]
  exact Nat.zero_le _

theorem enough (pad both : Bool) :
    ∀ a ∈ long, unassigned a both ⊆ Partial.alphabet ∧
    ∀ c ∈ Partial.alphabet, allowance pad both c + (unassigned a both).count c ≤ sharedSize pad c := by
  cases pad <;> cases both <;> decide +kernel

theorem covers (h : rule pad extend both v) (m : b ∈ sparePool) (outside : b ∉ v)
    (ha : a ∈ long) :
    let stock := v ++ v.take (leadingCount extend) ++ extras extend b ++ unassigned a both
    stock ⊆ Partial.alphabet ∧ ∀ c, stock.count c ≤ sharedSize pad c := by
  intro stock
  obtain ⟨s,left⟩ := enough pad both a ha
  have sub : v ⊆ Partial.alphabet := List.Subset.trans h.1.2.2.1 (roomCommon pad).2.2.2.1
  have all : stock ⊆ Partial.alphabet := by
    intro c hc
    rcases List.mem_append.mp hc with hc|hc
    · rcases List.mem_append.mp hc with hc|hc
      · rcases List.mem_append.mp hc with hc|hc
        · exact sub hc
        exact sub (List.take_subset _ _ hc)
      cases extend
      · exact (List.mem_singleton.mp hc).symm ▸ (roomCommon pad).2.1 m
      cases hc
    exact s hc
  refine ⟨all,?_⟩
  intro c
  by_cases present : c ∈ stock
  · unfold stock
    rw [List.count_append]
    exact Nat.le_trans (Nat.add_le_add_right (budget h m outside c) _) (left c (all present))
  rw [List.count_eq_zero_of_not_mem present]
  exact Nat.zero_le _

end Zodiac.Projection
