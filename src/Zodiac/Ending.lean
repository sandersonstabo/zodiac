import Zodiac.Direct

namespace Zodiac

private def extension (x : Short Char) (i : Fin 32) : Char :=
  match i.val with
  | 1 | 31 => 'S'
  | 7 => x 9
  | 8 => x 0
  | 9 => x 7
  | 26 => 'I'
  | 27 => 'N'
  | 28 => 'C'
  | 29 => 'H'
  | 30 => 'E'
  | _ => 'A'

theorem ending : EndingCriterion := by
  intro x
  constructor
  · rintro ⟨y, key, fits, a, _, b, _⟩
    obtain ⟨rules, _, _, i, _, _, j⟩ := necessary x y key fits
    exact ⟨rules, i.trans a, j.trans b⟩
  · rintro ⟨rules, i, j⟩
    have satisfies : ShortRules x ∧ LongRules (extension x) ∧ Links x (extension x) :=
      ⟨rules, ⟨rfl, rfl, rfl⟩, ⟨rfl, i, rfl, rfl, j⟩⟩
    exact ⟨extension x, canonical x (extension x), sufficient x _ satisfies,
      rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ending_forces_second {x : Short Char} {y : Long Char} {key : Key Char}
    (matchesKey : Fits key x y) (last : EndsInches y) : y 1 = 'S' ∧ key 'P' = 'H' := by
  have r := (necessary x y key matchesKey).2.1
  exact ⟨r.2.1.trans last.2.2.2.2.2, (matchesKey.2 29).trans last.2.2.2.1⟩

theorem cost_sublist (k : Key Char) {xs ys : List (Char × Char)} (h : List.Sublist xs ys) :
    mismatches k xs ≤ mismatches k ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih =>
    simp only [mismatches, List.map_cons, List.sum_cons] at *
    omega
  | cons_cons a _ ih =>
    simp only [mismatches, List.map_cons, List.sum_cons] at *
    omega

private theorem disagree (c a b : Char) (h : a ≠ b) :
    1 ≤ (if c = a then 0 else 1) + (if c = b then 0 else 1) := by
  by_cases ha : c = a
  · subst c
    simp [h]
  · simp [ha]

private def witness : Key Char
  | 'A' => 'A'
  | 'E' => 'L'
  | 'N' => 'F'
  | 'z' => 'R'
  | '0' => 'E'
  | 'K' => 'D'
  | 'M' => 'N'
  | '[' => 'U'
  | 'L' => 'N'
  | 'P' => 'H'
  | 'W' => 'E'
  | '9' => 'S'
  | _ => 'A'

theorem neuman : NeumanMinimum := by
  constructor
  · refine ⟨fun k => ?_, witness, by decide +kernel⟩
    have lower : List.Sublist [('N','F'), ('N','M')] (observations "ALFREDENEUMAN" "") := by
      decide +kernel
    apply Nat.le_trans _ (cost_sublist k lower)
    simpa [mismatches] using disagree (k 'N') 'F' 'M' (by decide)
  · refine ⟨fun k => ?_, witness, by decide +kernel⟩
    have lower : List.Sublist [('E','L'), ('N','F'), ('z','R'), ('N','M'), ('E','I'), ('z','C')]
        (observations "ALFREDENEUMAN" "INCHES") := by decide +kernel
    apply Nat.le_trans _ (cost_sublist k lower)
    have h₁ := disagree (k 'N') 'F' 'M' (by decide)
    have h₂ := disagree (k 'E') 'L' 'I' (by decide)
    have h₃ := disagree (k 'z') 'R' 'C' (by decide)
    simp only [mismatches, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

end Zodiac
