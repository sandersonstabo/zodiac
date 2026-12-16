import Zodiac.Copied.Screen

namespace Zodiac.Copied

open Rotation Runs Window Inverse
open Forward (Near clean fill edits)
open Whole (phrase masks guess)
open Exempt (value)

set_option maxRecDepth 32768
set_option maxHeartbeats 90000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {m u v w x y z : Word} {i j n : Nat} {a b c : Char}

theorem subsetSet (w : Word) (i : Nat) (c : Char) : w.eraseIdx i ⊆ w.set i c := by
  induction w generalizing i with
  | nil => simp
  | cons b w ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.eraseIdx_cons_succ,List.set_cons_succ]
      exact List.cons_subset_cons _ (ih i)

def changed (z : Word) (i : Nat) := z = z32.eraseIdx i ∨ ∃ b, z = z32.set i b

theorem remains (q : i ∈ slots) (h : changed z i) : z32 ⊆ z := by
  have f : ∀ j ∈ slots, z32 ⊆ z32.eraseIdx j := by decide +kernel
  rcases h with rfl|⟨b,rfl⟩
  · exact f i q
  exact List.Subset.trans (f i q) (subsetSet _ _ _)

theorem retained (q : i ∈ slots) (n : i ≠ 5) (t : i ≠ 13) (h : changed z i) :
    List.IsInfix inner z := by
  rcases h with rfl|⟨b,rfl⟩
  · have f : ∀ j ∈ slots, j ≠ 5 → j ≠ 13 → List.IsInfix inner (z32.eraseIdx j) := by decide +kernel
    exact f i q n t
  have d : ∀ j ∈ slots, j ≠ 5 → j ≠ 13 → j = 0 ∨ j = 1 ∨ j = 25 ∨ j = 31 := by decide +kernel
  rcases d _ q n t with rfl|rfl|rfl|rfl
  · exact ⟨(z32.set 0 b).take 5,(z32.set 0 b).drop 14,rfl⟩
  · exact ⟨(z32.set 1 b).take 5,(z32.set 1 b).drop 14,rfl⟩
  · exact ⟨(z32.set 25 b).take 5,(z32.set 25 b).drop 14,rfl⟩
  · exact ⟨(z32.set 31 b).take 5,(z32.set 31 b).drop 14,rfl⟩

theorem blockX : ∀ p ∈ fromX, p.1 ∈ z32 ∧ ∀ c ∈ p.2, c ∈ z32 ∧ p.1 ≠ c ∧
    List.IsInfix [p.1,p.1] (retain [p.1,c] z13) := by decide +kernel

theorem blockY : ∀ c ∈ fromY, c ∈ z32 ∧ 'O' ≠ c ∧
    List.IsInfix ['O','O'] (retain ['O',c] inner) := by decide +kernel

end Zodiac.Copied
