import Zodiac.Runs.Pairs

namespace Zodiac.Runs

open Rotation

variable {α : Type} [DecidableEq α]

def indices (a e n z m h f b l p : α) : List Nat :=
  (if a = h ∧ e = a then [0] else []) ++
  (if a = m ∧ e = f then [1] else []) ++
  (if a = z ∧ e = p then [2] else []) ++
  (if e = b ∧ n = h then [3] else []) ++
  (if e = a ∧ n = m then [4] else []) ++
  (if e = l ∧ n = z then [5] else []) ++
  (if n = h ∧ z = a then [6] else []) ++
  (if n = m ∧ z = f then [7] else []) ++
  (if h = a ∧ n = m then [8] else []) ++
  (if h = l ∧ n = z then [9] else []) ++
  (if n = h then [10] else []) ++
  (if a = h ∧ m = a then [11] else [])

set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 2048

theorem constrain (a e n z m h f b l p : α) (al : a ≠ l) (an : a ≠ n) (ap : a ≠ p)
    (af : a ≠ f) (em : e ≠ m) (zm : z ≠ m) (eh : e = h → e ≠ l)
    (nh : n = h → n ≠ m ∧ n ≠ z) : indices a e n z m h f b l p ∈ masks := by
  by_cases u : n = h
  · obtain ⟨v,w⟩ := nh u
    simp [indices,← u,v,w,an]
    repeat' first | split | decide +kernel | grind only
  · by_cases v : n = m
    · have w : n ≠ z := by grind
      simp [indices,← v,u,w,an,Ne.symm an]
      repeat' first | split | decide +kernel | grind only
    · by_cases w : n = z
      · simp [indices,← w,u,v,an]
        repeat' first | split | decide +kernel | grind only
      · simp [indices,u,v,w]
        repeat' first | split | decide +kernel | grind only

theorem tagged {β : Type} (p : Prop) [Decidable p] (x : Nat) (g : Nat → β) (tail : List β) :
    (if p then [x] else []).map g ++ tail = (if p then g x :: tail else tail) := by
  split <;> rfl

theorem choose (k : Key α) : hits k =
    decode (indices (k 'A') (k 'E') (k 'N') (k 'z') (k 'M') (k '[') (k 'f') (k 'k') (k 'L') (k 'P')) := by
  simp only [hits,sites,List.filter_cons,List.filter_nil,equalPair,link,decide_eq_true_eq,indices,decode,
    List.map_append,List.append_assoc]
  simp only [tagged]
  simp [left,right,z13,z32,symbols]

theorem restricted (k : Key α) (valid : Cycling k) : hits k ∈ families := by
  have eh : k 'E' = k '[' → k 'E' ≠ k 'L' := by
    intro a b
    have h := reduce valid (k 'E') ['E','[','L'] (by simp [← a, ← b])
    obtain ⟨f,l,r⟩ := common_walk h
    change Walk f ['E','['] at l
    change Walk f ['[','E','L'] at r
    exact (by decide : '[' ≠ 'L') (l.1.symm.trans r.2.1)
  rw [choose]
  apply List.mem_map_of_mem
  apply constrain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eh (twoExclusions k valid)
  all_goals first
    | exact prevent valid (by decide +kernel) (by decide +kernel)
    | exact Ne.symm (prevent valid (by decide +kernel) (by decide +kernel))

end Zodiac.Runs
