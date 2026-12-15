import Zodiac.Completion.Statements
import Zodiac.Misprint.Absent
import Zodiac.Misprint.Common

namespace Zodiac.Completion

open Misprint Rotation

variable {p : Placement} {f : Copy} {k g : Key Char}

theorem canonical : Canonical := by
  intro p hp f k h i hi
  by_cases site : i = 17+p.2
  · have zero : k '0' = 'E' := (outerCircles hp h).1 ▸ shortLetters h.1 (5,'E') (by decide)
    rw [clean, ite_eq_left site,zero,(onlyE p hp f k h _ hi).mpr site]
  · rw [intact hp h i hi site,clean,ite_eq_right site]

theorem survivor (ok : possible p) : p ∈ survivors :=
  List.mem_filter.mpr ⟨includes (permitted ok),decide_eq_true ok⟩

theorem facts : ∀ p ∈ survivors,
    clean p 22 = 'A' ∧ clean p 23 = 'M' ∧ clean p 21 = '[' ∧ clean p 42 = 'z' ∧
    (p.2 ≠ 23 → clean p 40 = 'E') ∧
    (∀ i ∈ long, clean p i = 'E' → p.2 ≠ 23) ∧
    (∀ i ∈ long, clean p i ∉ ['K','N','!']) := by decide +kernel

theorem readBoth (hp : layout p) (h : Realized p f k) (same : Agrees p g f k)
    {l : Char} (ne : l ≠ 'E') : Stream p g l = project k l (long.map f) := by
  unfold Stream project
  rw [List.filter_map,List.filter_map]
  have matchFilter : long.filter (fun i => decide (g (clean p i) = l)) =
      long.filter (fun i => decide (k (f i) = l)) := by
    apply List.filter_congr
    intro i hi
    simp [same _ hi]
  change (long.filter (fun i => decide (g (clean p i) = l))).map (clean p) = _
  rw [matchFilter]
  apply List.map_congr_left
  intro i hi
  obtain ⟨hj,he⟩ := List.mem_filter.mp hi
  have bad : i ≠ 17 + p.2 := fun eq =>
    ne ((of_decide_eq_true he).symm.trans ((onlyE _ hp _ _ h i hj).mpr eq))
  rw [clean,ite_eq_right bad,intact hp h i hj bad]

theorem singleE (hp : layout p) (only : ∀ i ∈ long, g (clean p i) = 'E' ↔ i = 17+p.2) :
    Stream p g 'E' = ['0'] := by
  unfold Stream project
  rw [List.filter_map]
  have eq : long.filter (fun i => decide (g (clean p i) = 'E')) = [17+p.2] := by
    have t : long.filter (fun i => decide (g (clean p i) = 'E')) =
        long.filter (fun i => decide (i = 17+p.2)) := by
      apply List.filter_congr
      intro i hi
      simp [only i hi]
    rw [t]
    have key : ∀ j ∈ long, long.filter (fun i => decide (i = j)) = [j] := by decide +kernel
    exact key _ (e_long hp)
  change (long.filter (fun i => decide (g (clean p i) = 'E'))).map (clean p) = _
  rw [eq]
  simp [clean]

end Zodiac.Completion
