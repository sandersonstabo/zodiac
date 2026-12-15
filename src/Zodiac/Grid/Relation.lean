import Zodiac.Grid.Statements
import Zodiac.Catalog.Split

namespace Zodiac.Grid

open Rotation Catalog Partial Multiplicity

variable {s : Word} {i a : Char} {k l : Key Char}

theorem present : glyphs ⊆ z13 ++ z32 ∧ z13 ++ z32 ⊆ glyphs ∧ z13 ⊆ frame ∧ glyphs.Nodup :=
  by decide +kernel

theorem projection : i ∈ project k a s ↔ i ∈ s ∧ k i = a := by simp [project]

theorem same (k : Key Char) (a : Char) (s : Word) (h : s ⊆ glyphs) :
    project k a s = retain (project k a glyphs) s := by
  unfold retain project
  apply List.filter_congr
  intro i hi
  simp [h hi]

theorem letters : Cycling l ↔ ∀ a, Allowed (project l a glyphs) := by
  have left (a : Char) := same l a z13 (fun _ hi => present.2.1 (List.mem_append_left _ hi))
  have right (a : Char) := same l a z32 (fun _ hi => present.2.1 (List.mem_append_right _ hi))
  simp only [Allowed,Cycling,← left,← right]

theorem band {i : Char} (inside : i ∈ glyphs) (fixed : Fixed s k)
    (agree : ∀ j ∈ s, l j = k j) (cycle : Cycling l) :
    Inside (i :: project k (l i) s) := by
  have sub : i :: project k (l i) s ⊆ project l (l i) glyphs := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact projection.mpr ⟨inside,rfl⟩
    obtain ⟨whereAt,e⟩ := projection.mp h
    exact projection.mpr ⟨fixed.2.1 whereAt,(agree _ whereAt).trans e⟩
  exact (((letters.mp cycle _).subset sub).clear).inside (sub.trans List.filter_sublist.subset)

theorem completed (fixed : Fixed s k) (h : Completes s k l) (i : Char) (hi : i ∈ glyphs) :
    l i ∈ choices s k i := by
  by_cases assigned : i ∈ s
  · simp [choices,assigned,h.1 i assigned]
  simp only [choices,ite_eq_right assigned,List.mem_filter,decide_eq_true_eq]
  exact ⟨h.2.2 i (present.1 hi),band hi fixed h.1 h.2.1⟩

theorem pinned (h : ∀ i ∈ glyphs, l i ∈ choices s k i) (i : Char) (hi : i ∈ glyphs)
    (hs : i ∈ s) : l i = k i := by simpa [choices,hs] using h i hi

theorem extendsFrame (sub : frame ⊆ s) : Splits s := by
  apply splits_iff.mpr
  intro i j edge
  exact (factor.hits edge).imp (fun seen => sub seen) (fun seen => sub seen)

end Zodiac.Grid
