import Zodiac.Typos.Layout

namespace Zodiac.Typos

open Rotation Turns Partial

def Tight (k : Key Char) :=
  (∀ c ∈ "DVjf8?O".toList, k c ≠ 'O' ∧ k c ≠ 'N') ∧
  k 'M' = 'N' ∧ k 'O' ≠ 'E' ∧ (k 'j' = 'X' → k 'O' ≠ 'X')

theorem bounds (w : Schedule) :
    skips w 'A' z13 + skips w 'N' z13 + skips w 'O' z13 +
    skips w 'E' z32 + skips w 'X' z32 ≤ both skips w := by
  have order : alphabet = ['A','B','C','D','E','F','G','H','I','J','K','L','M',
    'N','O','P','Q','R','S','T','U','V','W','X','Y','Z'] := by decide +kernel
  simp only [both,order,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem tight {w : Schedule} {y : Char} (h : Exact w 'I' y (24,15)) (l : both skips w ≤ 4)
    (notO : y ≠ 'O') (notN : y ≠ 'N') : Tight w.key := by
  have n := (limits _ _ _ _ h).2.1
  have a : 2 ≤ skips w 'A' z13 := (group h).1
  have cap := bounds w
  obtain ⟨ak,ek,nk,zk,ok,tk,mk,hk⟩ := Turns.known h
  have letter : w.key 'T' = 'N' := h.2.2.2 ('T','N') (by decide +kernel)
  refine ⟨?_,mk,?_,?_⟩
  · intro c hc
    have room : ∀ d ∈ "DVjf8?O".toList,
        d ∈ z13 ++ z32 ∧ d ≠ '0' ∧ [d,'z','M','T'].Nodup := by decide +kernel
    obtain ⟨mem,ne,uniq⟩ := room c hc
    have printed : z13 = ['A','E','N','z','0','K','0','M','0','[','N','A','M'] := by decide +kernel
    constructor
    · intro hit
      have small : skips w 'O' z13 = 0 := by omega
      have low := back (wheel w 'O') '0'
      have size := distinct (enter h.1 mem hit) (enter h.1 (by decide +kernel) ok) ne
      simp [skips,project,printed,ak,ek,nk,zk,ok,tk,mk,hk,notO,gaps] at small
      omega
    intro hit
    have small : skips w 'N' z13 ≤ 2 := by omega
    have low := back (wheel w 'N') 'M'
    have size : [c,'z','M','T'].length ≤ (wheel w 'N').length := by
      apply uniq.length_le_of_subset
      intro d hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl|rfl
      · exact enter h.1 mem hit
      · exact enter h.1 (by decide +kernel) zk
      · exact enter h.1 (by decide +kernel) mk
      exact enter h.1 (by decide +kernel) letter
    change 4 ≤ _ at size
    simp [skips,project,printed,ak,ek,nk,zk,ok,tk,mk,hk,notN,gaps] at small
    omega
  · intro same
    have fail := repeatForces (a:='E') h.1 '6' 'O' (h.2.2.2 ('6','E') (by decide +kernel))
      (by decide +kernel) (z32.take 14) ⟨z32.drop 14,(List.take_append_drop ..).symm⟩
      (by decide +kernel) (by decide +kernel) same
    omega
  intro j same
  have fail := repeatForces (a:='X') h.1 'j' 'O' j (by decide +kernel) (z32.take 14)
    ⟨z32.drop 14,(List.take_append_drop ..).symm⟩ (by decide +kernel) (by decide +kernel) same
  omega

end Zodiac.Typos
