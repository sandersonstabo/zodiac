import Zodiac.Terms.Trio

namespace Zodiac.Terms

open Rotation Runs Counting Window Inverse
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}

def sole (k : Key Char) (a : Char) :=
  ∀ b ∈ z13 ++ z32, ∀ c ∈ z13 ++ z32, k b = a → k c = a → b = c

def opening (k : Key Char) (a : Char) :=
  sole k 'H' ∧ k 'A' = k 'C' ∧ k 'A' = a ∧ 'H' ∈ z13.map k

def feasible (a : Char) (i : Nat) :=
  ∃ k, opening k a ∧ position (z32.map k) distance i

def four := [(4,'E'),(6,'C'),(23,'C'),(25,'I')]

def OneLink : Prop := ∀ a i, feasible a i ↔ (i,a) ∈ four

def Excludes : Prop :=
  ∀ pad extend x y t, simultaneous pad extend x y → position y distance t →
  'H' ∉ x ∧ 'C' ∉ x

def inch := "INCH".toList

def Singular : Prop :=
  ∀ k a i, opening k a → a ∈ long → position (z32.map k) inch i →
    i = 4 ∧ k '[' = 'H' ∧ k 'O' = 'N'

def BothForms : Prop :=
  ∀ pad extend x y t, simultaneous pad extend x y → position y inch t → 'H' ∉ x

def Fourth : Prop :=
  ∀ k t, sole k 'H' → k 'z' = 'H' → position (z32.map k) inch t →
    t = 25 ∧ k 'C' = 'I' ∧ k 'E' = 'N' ∧ k 'L' = 'C'

instance (k : Key Char) (a : Char) : Decidable (sole k a) := by
  unfold sole
  infer_instance

instance (k : Key Char) (a : Char) : Decidable (opening k a) := by
  unfold opening
  infer_instance

theorem loneH (g : fits k (large pad)) : sole k 'H' := by
  intro b hb c hc eq eq'
  apply Classical.byContradiction
  intro ne
  have bound := double g hb hc ne (eq.trans eq'.symm)
  rw [eq] at bound
  have size : large pad 'H' = 1 := by cases pad <;> decide +kernel
  omega

theorem loneC (g : fits k (large pad)) : sole k 'C' := by
  intro b hb c hc eq eq'
  apply Classical.byContradiction
  intro ne
  have bound := double g hb hc ne (eq.trans eq'.symm)
  rw [eq] at bound
  have size : large pad 'C' = 1 := by cases pad <;> decide +kernel
  omega

theorem shared {c : Char} (p : position (z32.map k) w i)
    (hw : j < w.length) (pin : atPos w j = a)
    (unique : sole k a) (read : k c = a) (visible : c ∈ z13) :
    atPos z32 (i+j) = c := by
  have m := p.1
  have size : i+j < z32.length := by change i+j < 32; omega
  have eq := (relative p (markOrder k).1 hw).trans pin
  rw [aligned size] at eq
  rw [Inverse.atIndex size]
  have mem := List.getElem_mem size
  exact unique _ (List.mem_append_right _ mem) _ (List.mem_append_left _ visible) eq read

theorem options (h : opening k a) (p : position (z32.map k) w i)
    (longEnough : 4 ≤ w.length) (hit : atPos w 3 = 'H') :
    i = 4 ∨ i = 6 ∨ i = 23 ∨ i = 25 := by
  obtain ⟨u,ac,_,m⟩ := h
  obtain ⟨c,hc,eq⟩ := List.mem_map.mp m
  have origin := shared (j := 3) p longEnough hit u eq hc
  have table : ∀ t ∈ List.range 29, atPos z32 (t+3) ∈ z13 →
      t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 23 ∨ t = 25 := by decide +kernel
  have sz := p.1
  have found := table i (List.mem_range.mpr (by omega)) (origin.symm ▸ hc)
  have not5 : i ≠ 5 := by
    rintro rfl
    change 'A' = c at origin
    subst c
    have bad := u 'A' (by decide +kernel) 'C' (by decide +kernel) eq (ac.symm.trans eq)
    contradiction
  omega

theorem fourth : Fourth := by
  intro k t lone eq p
  have origin := shared (j := 3) p (by decide +kernel) (by decide +kernel : atPos inch 3 = 'H') lone eq (by decide +kernel)
  have table : ∀ t ∈ List.range 29, atPos z32 (t+3) = 'z' → t = 25 := by decide +kernel
  have sz : t+4 ≤ 32 := p.1
  have yes := table t (List.mem_range.mpr (by omega)) origin
  subst t
  have len := (markOrder k).1
  exact ⟨rfl,relative (j := 0) p len (by decide +kernel),
    relative (j := 1) p len (by decide +kernel),relative (j := 2) p len (by decide +kernel)⟩

end Zodiac.Terms
