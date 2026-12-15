import Zodiac.Grid.Relation
import Zodiac.Counting.Product

namespace Zodiac.Grid

open Rotation Catalog Partial Multiplicity

variable {s : Word} {k l : Key Char}

theorem fromChoices (fixed : Fixed s k) (h : ∀ i ∈ glyphs, l i ∈ choices s k i) :
    Completes s k l := by
  obtain ⟨backbone,sub,upper,allowed⟩ := fixed
  have agree (i : Char) (hi : i ∈ s) := pinned h i (sub hi) hi
  have unused (i : Char) (hi : i ∈ glyphs) (none : i ∉ s) :
      l i ∈ alphabet ∧ Inside (i :: project k (l i) s) := by
    simpa [choices,none] using h i hi
  have caps (i : Char) (hi : i ∈ glyphs) : l i ∈ alphabet := by
    by_cases old : i ∈ s
    · rw [agree i old]
      exact upper _ old
    exact (unused i hi old).1
  refine ⟨agree,letters.mpr ?_,fun i hi => caps i (present.2.1 hi)⟩
  intro a
  have small : retain s (project l a glyphs) ⊆ project k a s := by
    intro i hi
    obtain ⟨seen,old⟩ := keep.mp hi
    exact projection.mpr ⟨old,(agree i old).symm.trans (projection.mp seen).2⟩
  have start : Allowed (project k a s) := by
    by_cases ha : a ∈ alphabet
    · exact (allowed a ha).allowed
    apply (allowed 'A' (by decide +kernel)).allowed.subset
    intro i hi
    obtain ⟨hs,eq⟩ := projection.mp hi
    exact False.elim (ha (eq ▸ upper i hs))
  apply extendsFrame backbone _ List.filter_sublist.subset (start.subset small)
  intro i hi
  obtain ⟨seen,he⟩ := projection.mp hi
  by_cases old : i ∈ s
  · apply start.subset
    intro j hj
    rcases List.mem_cons.mp hj with rfl | x
    · exact projection.mpr ⟨old,(agree _ old).symm.trans he⟩
    exact small x
  have larger := (unused i seen old).2.allowed
  rw [he] at larger
  apply larger.subset
  intro j hj
  exact List.mem_cons.mpr ((List.mem_cons.mp hj).imp_right (fun u => small u))

theorem lengths (s : Word) (k : Key Char) (i : Char) : (choices s k i).Nodup := by
  unfold choices
  split
  · simp
  exact List.filter_sublist.nodup (show alphabet.Nodup by decide +kernel)

theorem interchangeable (fixed : Fixed s k) {j : Key Char} (left : Completes s k l)
    (right : Completes s k j) : glyphs.map l = glyphs.map j ↔ z32.map l = z32.map j := by
  rw [List.map_inj_left,List.map_inj_left]
  constructor
  · exact fun h i hi => h i (present.2.1 (List.mem_append_right _ hi))
  intro h i hi
  rcases List.mem_append.mp (present.1 hi) with known | extra
  · have pinned := fixed.1 (present.2.2.1 known)
    exact (left.1 i pinned).trans (right.1 i pinned).symm
  exact h i extra

theorem product : Product := by
  intro s k fixed
  have same (l : Key Char) : Completes s k l ↔ Counting.Grid glyphs (choices s k) l :=
    ⟨completed fixed,fromChoices fixed⟩
  refine ⟨same,?_⟩
  have rows := Counting.grid (A := choices s k) present.2.2.2 (fun i _ => lengths s k i)
  have counted : Counting.Size (Counting.Draw glyphs (Completes s k)) (total s k) := by
    apply rows.transport
    intro w
    simp only [Counting.Draw,same]
  exact Counting.exchange counted (fun _ a _ b => interchangeable fixed a b)

end Zodiac.Grid
