import Zodiac.Whole.Counts
import Zodiac.Whole.Enumerations
import Zodiac.Inverse.Cells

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

theorem equalPool : found = references := by
  rw [found,angleFirstOnly,distanceFirstOnly]
  rfl

theorem listed (h : phrase w) (g : Near w y) (s : copiesAgree y) : w ∈ references := by
  rw [← equalPool]
  exact inside h g s

theorem words (e : w ∈ references) : phrase w := by
  rw [← equalPool] at e
  exact (List.mem_append.mp e).elim valid valid

theorem seen (e : w ∈ references) : checked w = true := List.all_eq_true.mp allChecked _ e

theorem exactExclusion : Exact := by
  intro w h s
  have n : Near w w := by
    cases w with
    | nil => exact .done
    | cons a w => exact .replace a a w
  have p := seen (listed h n s)
  obtain ⟨r,t,u⟩ := applies s
  simp [checked,pair,s.1,r,t,u] at p

theorem entered (e : y ∈ spellings) : copiesAgree y ∧ atPos y 8 ≠ atPos y 25 := by
  have p := List.all_eq_true.mp allPassed _ e
  simp [passed,pair] at p
  obtain ⟨⟨⟨⟨l,r⟩,s⟩,t⟩,u⟩ := p
  exact ⟨⟨l,by simp [Inverse.pairs,r,s,t]⟩,u⟩

theorem classify : (phrase w ∧ Near w y ∧ copiesAgree y) ↔ w ∈ references ∧ y ∈ outcomes w := by
  constructor
  · rintro ⟨h,g,e⟩
    have m := listed h g e
    exact ⟨m,represented (seen m) g e⟩
  rintro ⟨m,g⟩
  exact ⟨words m,admitted (seen m) g,(entered (List.mem_flatMap.mpr ⟨_,m,g⟩)).1⟩

theorem restriction : Restriction := by
  intro w y h g e
  obtain ⟨m,f⟩ := classify.mp ⟨h,g,e⟩
  have c := seen m
  simp only [checked,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at c
  exact ⟨c.1.1.2,(entered (List.mem_flatMap.mpr ⟨_,m,f⟩)).2⟩

theorem noFirst : NoFirst := by
  intro k w h g
  exact (restriction w _ h g (markOrder k)).2

theorem noExtension (h : phrase w) (g : Near w y) (l : y.length = 32) : ¬ withLink true y := by
  rintro ⟨⟨r,s,t⟩,b⟩
  exact (restriction w y h g ⟨l,by simp [Inverse.pairs,r,s,t]⟩).2 (b rfl)

theorem sourceIff : w ∈ references ↔ phrase w ∧ appears w := by
  constructor
  · intro m
    have k := List.all_eq_true.mp nonempty _ m
    have b : ∃ y, y ∈ outcomes w := by
      cases h : outcomes w with
      | nil => simp [h] at k
      | cons a l => exact ⟨a,by simp⟩
    obtain ⟨y,g⟩ := b
    exact ⟨words m,y,(classify.mpr ⟨m,g⟩).2⟩
  rintro ⟨h,y,g,s⟩
  exact listed h g s

theorem spelled : y ∈ spellings ↔ reading y := by
  constructor
  · intro e
    obtain ⟨w,m,g⟩ := List.mem_flatMap.mp e
    obtain ⟨p,q,r⟩ := classify.mpr ⟨m,g⟩
    exact ⟨r,w,p,q⟩
  rintro ⟨r,w,p,q⟩
  exact List.mem_flatMap.mpr ⟨w,classify.mp ⟨p,q,r⟩⟩

theorem totalSources : TotalSources := ⟨references,sourceCount.1,sourceCount.2,fun _ => sourceIff⟩
theorem totalReadings : TotalReadings := ⟨spellings,literalCount.1,literalCount.2,fun _ => spelled⟩

end Zodiac.Whole
