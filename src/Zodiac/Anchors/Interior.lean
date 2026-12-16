import Zodiac.Anchors.Floor
import Zodiac.Swap.Count

namespace Zodiac.Anchors

open Rotation Clues Interior Partial

def adjusted (x y s : Char) :=
  if s = 'E' then x else if s = '[' then y else
  if s = 'N' then 'M' else if s = 'K' then 'T' else
  if s = '0' then 'O' else if s = 'z' then 'N' else
  if x = 'B' then 'F' else 'B'

def tested (x y : Char) :=
  let k := adjusted x y
  (Multiplicity.Upper k Covering.inner ∧ Panel.Distinct k) ∧ Interior.Free k ∧
    mismatches k (span x y) = 4

instance (x y : Char) : Decidable (tested x y) := by
  unfold tested Multiplicity.Upper Panel.Distinct Interior.Free
  infer_instance

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem verified : ∀ x ∈ alphabet, ∀ y ∈ alphabet,
    x ∉ ['M','O'] → y ≠ 'O' → tested x y := by decide +kernel

theorem agree (x y : Char) (j : Key Char) (h : ∀ i ∈ z13, j i = adjusted x y i) :
    mismatches j (span x y) = mismatches (adjusted x y) (span x y) := by
  unfold mismatches
  congr 1
  apply List.map_congr_left
  intro q hq
  have old : q.1 ∈ z13 := by
    rcases List.mem_append.mp hq with a | b
    · exact (List.of_mem_zip (List.mem_filter.mp a).1).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at b
    rcases b with rfl | rfl <;> dsimp only <;> decide +kernel
  rw [h _ old]

theorem standard {x y : Char} (hx : x ∈ alphabet) (hy : y ∈ alphabet)
    (a : x ∉ ['M','O']) (b : y ≠ 'O') : Attained x y 4 := by
  obtain ⟨both,free,four⟩ := verified _ hx _ hy a b
  have shared := (Swap.constraints _).mpr both
  obtain ⟨p,hp,j,cyc,same,marks⟩ := (Interior.four _).mp ⟨shared.2,free⟩
  refine ⟨j,cyc,p.mask,(geometry _ hp).1,?_⟩
  have zero : under p.mask p.mask = 0 := by simp [under]
  rw [agree x y j same,four]
  have e := cost marks p.mask
  omega

end Zodiac.Anchors
