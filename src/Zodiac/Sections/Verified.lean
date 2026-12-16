import Zodiac.Sections.Check

namespace Zodiac.Sections

open Rotation Runs Window Inverse
open Conjunction (begins target)
open Attestation (utterance lexicon second)
open Outside (beginning ending exact relaxed)
open Unlink (pair joint third fourth links free)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws vs ls rs : List Word}

def groups (i : Nat) := if i < 2 then 8 else 9

theorem batches (i j : Nat) (hi : i < 4) (hj : j < groups i) : batch i j = true := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · change j < 8 at hj
    have g : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact group0_0
    · exact group0_1
    · exact group0_2
    · exact group0_3
    · exact group0_4
    · exact group0_5
    · exact group0_6
    · exact group0_7
  · change j < 8 at hj
    have g : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact group1_0
    · exact group1_1
    · exact group1_2
    · exact group1_3
    · exact group1_4
    · exact group1_5
    · exact group1_6
    · exact group1_7
  · change j < 9 at hj
    have g : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact group2_0
    · exact group2_1
    · exact group2_2
    · exact group2_3
    · exact group2_4
    · exact group2_5
    · exact group2_6
    · exact group2_7
    · exact group2_8
  · change j < 9 at hj
    have g : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact group3_0
    · exact group3_1
    · exact group3_2
    · exact group3_3
    · exact group3_4
    · exact group3_5
    · exact group3_6
    · exact group3_7
    · exact group3_8

theorem checked (i : Nat) (h : i < 4) : (tasks i).all (check i) = true := by
  have index : ∀ i ∈ List.range 4, ∀ t ∈ tasks i,
      ∃ j ∈ List.range (groups i), t ∈ ((tasks i).drop (4*j)).take 4 := by decide +kernel
  apply List.all_eq_true.mpr
  intro t m
  obtain ⟨j,lt,s⟩ := index i (List.mem_range.mpr h) _ m
  exact List.all_eq_true.mp (batches _ _ h (List.mem_range.mp lt)) _ s

theorem applyCheck (i : Nat) (h : i < 4) (m : Matches (checks i).1 x) (e : relaxed x) :
    (checks i).2 x = true := by
  have ne : ∀ i ∈ List.range 4, [] ∉ (checks i).1 := by decide +kernel
  exact conclude m (ne i (List.mem_range.mpr h)) e (checked i h)

theorem noU (m : Matches withU x) (e : relaxed x) : False := by
  have t : false = true := applyCheck 0 (by decide +kernel) m e
  contradiction

theorem limitV (m : Matches withV x) (e : relaxed x) :
    (x.count 'O' = 2 → x ∈ mixed) ∧ (x.count 'O' = 3 → x = "GVORTOO".toList) := by
  have t : counts x = true := applyCheck 1 (by decide +kernel) m e
  simp [counts] at t
  exact ⟨fun h => t.1.resolve_left (fun ne => ne h),fun h => t.2.resolve_left (fun ne => ne h)⟩

theorem twoO (m : Matches double x) (n : x.count 'O' = 3) (e : relaxed x) :
    x = alternate ∨ x ∈ alternates := by
  have t : odd x = true := applyCheck 2 (by decide +kernel) m e
  simpa [odd,excludes,n] using t

theorem forbidden (m : Matches excess x) (n : x.count 'O' = 3) (e : relaxed x) : False := by
  have t : excludes x = true := applyCheck 3 (by decide +kernel) m e
  simp [excludes,n] at t

end Zodiac.Sections
