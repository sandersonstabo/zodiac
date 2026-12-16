import Zodiac.Ends.Moves

namespace Zodiac.Ends

open Rotation

set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

def atHook (y : Word) := (35-(stripAt y).idxOf '[')%13

theorem allAtIff (y : Word) (len : y.length = 32) :
    allAt y ↔ targetHit y (atHook y) := by
  constructor
  · rintro ⟨r,hr,hit⟩
    have once := hit '[' (by decide +kernel)
    have bound : (stripAt y).idxOf '[' ≤ 32 := by
      have le := List.idxOf_le_length (a := '[') (l := stripAt y)
      have k : (stripAt y).length ≤ y.length := List.length_filter_le _ _
      omega
    have fact : ∀ j ∈ List.range 13, z13.getD j ' ' = '[' → j = 9 := by decide +kernel
    have eq := fact _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))) once
    have unique : ∀ m ∈ List.range 33, ∀ k ∈ List.range 13, (m+k)%13 = 9 → k = (35-m)%13 :=
      by decide +kernel
    have e : r = atHook y := unique _ (List.mem_range.mpr (by omega)) _ hr eq
    rw [←e]
    exact hit
  · exact fun h => ⟨atHook y,List.mem_range.mpr (Nat.mod_lt _ (by decide)),h⟩

theorem exchangePerm (x : Word) (i j : Nat) (hi : i < x.length) (hj : j < x.length) :
    (exchangeAt x i j).Perm x := by
  rw [exchangeAt,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
  exact List.set_set_perm hi hj

theorem oneCell (i j : Nat) (lt : i < j) (bound : j < 13) :
    exactInput (exchangeAt z13 i j) ↔ shortExchange i j := by
  constructor
  · rintro ⟨r,h⟩
    have hook := (fixedEdges h).2.2.2.1
    have cases : ∀ a ∈ List.range 13, ∀ b ∈ List.range 13, a < b →
        (exchangeAt z13 a b).getD 10 ' ' = '[' → shortExchange a b := by
      unfold shortExchange
      decide +kernel
    exact cases i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr bound) lt hook
  · rintro ⟨rfl,rfl⟩
    exact ⟨6,by unfold lines; decide +kernel⟩

theorem coverMoves : ∀ i ∈ List.range 32, ∀ j ∈ List.range 32, i < j →
    (targetHit (exchangeAt z32 i j) (atHook (exchangeAt z32 i j)) ↔
      longExchange i j ∨ (i = 7 ∧ j = 20)) := by
  unfold targetHit longExchange
  decide +kernel

theorem moves : Moves := by
  have perm (i j : Nat) (h : i < j) (k : j < 32) : (exchangeAt z32 i j).Perm z32 :=
    exchangePerm _ _ _ (show i < 32 by omega) k
  refine ⟨oneCell,?_,?_⟩
  · intro i j h k
    have proof := (allAtIff _ (show (exchangeAt z32 i j).length = 32 from (perm i j h k).length_eq)).trans
      (coverMoves _ (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr k) h)
    refine ⟨proof,?_⟩
    rw [proof]
    constructor
    · rintro ⟨ok|⟨rfl,rfl⟩,both⟩
      · exact ok
      · exact False.elim ((by unfold bothAt; decide +kernel : ¬bothAt (exchangeAt z32 7 20)) both)
    · intro given
      refine ⟨.inl given,?_⟩
      rcases given with ⟨rfl|rfl,rfl⟩ <;> unfold bothAt <;> decide +kernel
  · intro i j h k
    simp only [stripAt,(perm i j h k).count_eq]

end Zodiac.Ends
