import Zodiac.Counting.Product
import Zodiac.Free.Quiet

namespace Zodiac.Free

open Rotation Clues Partial Covering Turns Counting

def tail := ['L','P','W']

def cells (r : Nat) (i : Char) := alphabet.filter fun a =>
  decide ((∀ q ∈ marks r, i = q.1 → a = q.2) ∧
    (a ∈ restricted → (i,a) ∈ marks r ∨ (a = 'S' ∧ i = 'k' ∧ r ≠ 20)) ∧
    (i = 'C' → a ≠ 'A' ∧ a ≠ 'T') ∧ (i = '9' → a ≠ 'T'))

def row (r : Nat) (c i : Char) :=
  if i = 'C' then [c] else if i ∈ tail then (cells r i).filter (· != c) else cells r i

def amount (r : Nat) (c : Char) := (pack.map fun i => (row r c i).length).prod

def batch (r : Nat) (c : Char) := Draw z32 (Grid pack (row r c))

set_option maxRecDepth 8192
set_option maxHeartbeats 128000000

theorem listed : ∀ r ∈ starts, ∀ q ∈ marks r, q.1 ∈ pack := by decide +kernel

theorem member {k : Key Char} {r : Nat} (h : conforms k r) (i : Char) (hi : i ∈ pack) :
    k i ∈ cells r i := by
  have mem := (order false).2.1 hi
  obtain ⟨_,upper,matchKey,all,a,t,u,_⟩ := h
  apply List.mem_filter.mpr
  refine ⟨upper _ mem,decide_eq_true ?_⟩
  exact ⟨fun q hq same => (congrArg k same).trans (matchKey q hq),
    all _ mem,fun eq => eq.symm ▸ (And.intro a t),fun eq => eq.symm ▸ u⟩

theorem enterRow {k : Key Char} {r : Nat} (h : conforms k r) : Grid pack (row r (k 'C')) k := by
  intro i hi
  unfold row
  split
  · simp_all only [List.mem_singleton]
  split
  · exact List.mem_filter.mpr ⟨member h _ hi,bne_iff_ne.mpr (h.2.2.2.2.2.2.2 _ (by assumption))⟩
  exact member h _ hi

theorem first {k : Key Char} {c : Char} {r : Nat} (g : Grid pack (row r c) k) : k 'C' = c :=
  List.mem_singleton.mp (show k 'C' ∈ [c] from g 'C' (by decide +kernel))

theorem leave {k : Key Char} {r : Nat} {c : Char} (hr : r ∈ starts) (hc : c ∈ cells r 'C')
    (g : Grid pack (row r c) k) : conforms k r := by
  have key := first g
  have localAt (i : Char) (hi : i ∈ pack) :
      k i ∈ cells r i ∧ (i ∈ tail → k i ≠ k 'C') := by
    have val := g i hi
    unfold row at val
    by_cases same : i = 'C'
    · subst i
      exact ⟨key.symm ▸ hc,fun bad => False.elim ((by decide +kernel : 'C' ∉ tail) bad)⟩
    rw [ite_eq_right same] at val
    split at val
    · obtain ⟨mem,ne⟩ := List.mem_filter.mp val
      rw [key]
      exact ⟨mem,fun _ => bne_iff_ne.mp ne⟩
    exact ⟨val,by intro bad; contradiction⟩
  have ok (i : Char) (hi : i ∈ pack) := of_decide_eq_true (List.mem_filter.mp (localAt i hi).1).2
  have head := (ok 'C' (by decide +kernel)).2.2.1 rfl
  exact ⟨hr,fun i hi => (List.mem_filter.mp (localAt i ((order false).2.2 hi)).1).1,
    fun q hq => (ok q.1 (listed _ hr q hq)).1 q hq rfl,
    fun i hi => (ok i ((order false).2.2 hi)).2.1,head.1,head.2,
    (ok '9' (by decide +kernel)).2.2.2 rfl,
    fun i hi => (localAt i ((by decide +kernel : tail ⊆ pack) hi)).2 hi⟩

theorem degrees : ∀ r ∈ starts, ((cells r 'C').map (amount r)).sum =
    if r = 20 then 147116550227732820 else 120456801622080000 := by decide +kernel

end Zodiac.Free
