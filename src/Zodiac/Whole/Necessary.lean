import Zodiac.Whole.Screen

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

theorem extraNecessary (h : extra w y i) (f : meets y) : shorter w = true := by
  obtain ⟨a,b,c⟩ := f
  have p0 := h.2 0
  have p1 := h.2 1
  have p5 := h.2 5
  have p13 := h.2 13
  have p25 := h.2 25
  have p31 := h.2 31
  simp only [shorter,pair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  grind

theorem missingNecessary (h : missing w y i) (f : meets y) : longer w = true := by
  obtain ⟨a,b,c⟩ := f
  have p0 := h.2 0
  have p1 := h.2 1
  have p5 := h.2 5
  have p13 := h.2 13
  have p25 := h.2 25
  have p31 := h.2 31
  simp only [longer,pair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  grind

theorem stableNecessary (h : stable w y i) (f : meets y) : equal w = true := by
  obtain ⟨a,b,c⟩ := f
  have p0 := h.2 0
  have p1 := h.2 1
  have p5 := h.2 5
  have p13 := h.2 13
  have p25 := h.2 25
  have p31 := h.2 31
  simp only [equal,pair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  grind

theorem swapNecessary (h : swap w y i) (f : meets y) : equal w = true := by
  obtain ⟨a,b,c⟩ := f
  have p0 := h.2 0
  have p1 := h.2 1
  have p5 := h.2 5
  have p13 := h.2 13
  have p25 := h.2 25
  have p31 := h.2 31
  simp only [equal,pair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  grind

theorem screen (h : Near w y) (g : copiesAgree y) :
    31 ≤ w.length ∧ w.length ≤ 33 ∧ possible w w.length = true := by
  obtain ⟨i,b⟩ := alignment h
  have n := g.1
  have f := applies g
  rcases b with m|m|m|m
  · have b := m.1
    have l : w.length = 31 := by omega
    simpa [possible,l] using extraNecessary m f
  · have b := m.1
    have l : w.length = 33 := by omega
    simpa [possible,l] using missingNecessary m f
  · have b := m.1
    have l : w.length = 32 := by omega
    simpa [possible,l] using stableNecessary m f
  · have b := m.1
    have l : w.length = 32 := by omega
    simpa [possible,l] using swapNecessary m f

end Zodiac.Whole
