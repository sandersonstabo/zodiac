import Zodiac.Prefix.Early

namespace Zodiac.Prefix

open Turns Clues Precedence Rotation

theorem noLetters {w : Schedule} {x : Char} {d : Nat}
    (ok : Exact w x 'I' (5,d)) (lo : 18 ≤ d) (hi : d ≤ 23) (l : both skips w ≤ 4)
    (off : x ≠ 'O') : ∀ c ∈ z32.take 4, w.key c ≠ 'O' ∧ w.key c ≠ 'N' := by
  obtain ⟨a,n,_⟩ := limits _ _ _ _ ok
  have cap := allowance w
  have pick : ∀ j ∈ [18,19,20,21,22,23], ∃ c ∈ "6FDVj%".toList,
      (c,'N') ∈ Covering.pins (5,j) := by decide +kernel
  obtain ⟨q,hq,qN⟩ := pick d (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)
  have available : ∀ q ∈ "6FDVj%".toList, q ∈ z32 ∧ ∀ c ∈ z32.take 4,
      c ∈ z32.take 9 ∧ c ∈ z32 ∧ c ≠ '0' ∧ [c,q,'z','M'].Nodup := by decide +kernel
  have knownQ : w.key q = 'N' := ok.2.2.2 _ qN
  have printed : z13 = ['A','E','N','z','0','K','0','M','0','[','N','A','M'] := by decide +kernel
  obtain ⟨ak,ek,nk,zk,okey,tk,mk,hk⟩ := known ok
  intro c hc
  obtain ⟨earliest,mem,ne,diff⟩ := (available q hq).2 c hc
  have attached := List.mem_append_right z13 mem
  constructor
  · intro hit
    have cost : skips w 'O' z13 ≤ 1 := by omega
    have mn := back (wheel w 'O') '0'
    have size := distinct (enter ok.1 attached hit) (enter ok.1 (by decide +kernel) okey) ne
    simp [skips,project,printed,ak,ek,nk,zk,okey,tk,mk,hk,off,gaps] at cost
    omega
  intro hit
  have size : [c,q,'z','M'].length ≤ (wheel w 'N').length := by
    apply diff.length_le_of_subset
    rintro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact enter ok.1 attached hit
    · exact enter ok.1 (List.mem_append_right _ (available _ hq).1) knownQ
    · exact enter ok.1 (by decide +kernel) zk
    exact enter ok.1 (by decide +kernel) mk
  change 4 ≤ _ at size
  have mn := back (wheel w 'N') 'M'
  have cost : skips w 'N' z13 + skips w 'N' z32 ≤ 3 := by omega
  rw [skips] at cost
  apply before ok.1 zk mk _ _ c earliest hit <;>
    by_cases isN : x = 'N' <;>
    simp [project,printed,ak,ek,nk,zk,okey,tk,mk,hk,isN,gaps] at cost <;>
    omega

end Zodiac.Prefix
