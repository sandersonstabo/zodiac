import Zodiac.Whole.Statements

namespace Zodiac.Whole

open Rotation Window Inverse
open Forward (Near)
open Grammar (Expr)
open Local (menu joins text headText)

set_option maxRecDepth 32768
set_option maxHeartbeats 98000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {d link : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {q p : Expr} {s : String}

theorem consAt (a : Char) (v : Word) (i : Nat) : atPos (a::v) (i+1) = atPos v i := rfl

theorem prepend (h : alignedAt w y i) (a : Char) : alignedAt (a::w) (a::y) (i+1) := by
  rcases h with ⟨e,r⟩|⟨e,r⟩|⟨e,r⟩|⟨e,r⟩
  · refine .inl ⟨by simp [e],?_⟩
    rintro (_|j) hj
    · rfl
    rw [consAt,r j (by omega)]
    split
    · rw [ite_eq_left (by omega),consAt]
    rw [ite_eq_right (by omega),show j+1-1 = j-1+1 by omega,consAt]
  · refine .inr (.inl ⟨by simp [e],?_⟩)
    rintro (_|j)
    · rfl
    rw [consAt,r]
    split
    · rw [ite_eq_left (by omega),consAt]
    rw [ite_eq_right (by omega),consAt]
  · refine .inr (.inr (.inl ⟨by simp [e],?_⟩))
    rintro (_|j) hj
    · rfl
    rw [consAt,consAt,r j (by omega)]
  · refine .inr (.inr (.inr ⟨by simp [e],?_⟩))
    rintro (_|j)
    · rfl
    rw [consAt,r]
    by_cases one : j = i
    · simp [one,consAt]
    by_cases two : j = i+1
    · simp [two,consAt]
    simp [one,two,consAt]

theorem alignment (h : Near w y) : ∃ i, alignedAt w y i := by
  induction h with
  | done => exact ⟨0,.inr (.inr (.inl ⟨rfl,fun _ _ => rfl⟩))⟩
  | keep c _ ih =>
    obtain ⟨i,g⟩ := ih
    exact ⟨_,prepend g c⟩
  | replace a b w =>
    refine ⟨0,.inr (.inr (.inl ⟨rfl,?_⟩))⟩
    rintro (_|j) h
    · contradiction
    rfl
  | add a w =>
    refine ⟨0,.inl ⟨rfl,?_⟩⟩
    rintro (_|j) h
    · contradiction
    rfl
  | «omit» a w => exact ⟨0,.inr (.inl ⟨rfl,fun _ => rfl⟩)⟩
  | reverse a b w =>
    refine ⟨0,.inr (.inr (.inr ⟨rfl,?_⟩))⟩
    rintro (_|(_|j)) <;> rfl

end Zodiac.Whole
