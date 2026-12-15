import Zodiac.Misprint.Statements
import Zodiac.Rotation.Exclusions

namespace Zodiac.Misprint

open Rotation

def glyphs (p : Placement) : List Site :=
  [(13+p.1,'R'),(14+p.1,'A'),(15+p.1,'D'),(16+p.1,'I'),
   (17+p.1,'A'),(18+p.1,'N'),(19+p.1,'S'),(13+p.2,'I'),
   (14+p.2,'N'),(15+p.2,'C'),(16+p.2,'H'),(17+p.2,'E'),(18+p.2,'S')]

theorem spell (p : Placement) : words p = glyphs p := by
  simp [words,write,glyphs,List.range',List.zip]
  <;> grind

theorem mem_short {i : Nat} : i ∈ short ↔ 1 ≤ i ∧ i ≤ 13 := by
  simp only [short,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨j,w,rfl⟩; omega
  · intro h; exact ⟨i-1,by omega,by omega⟩

theorem mem_long {i : Nat} : i ∈ long ↔ 14 ≤ i ∧ i ≤ 45 := by
  simp only [long,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨j,w,rfl⟩; omega
  · intro h; exact ⟨i-14,by omega,by omega⟩

theorem wrong {i : Nat} {f : Copy} (hi : 1 ≤ i ∧ i ≤ 45) :
    i ∈ mistakes f ↔ f i ≠ original i := by
  simp only [mistakes,List.mem_filter,List.mem_append,mem_short,mem_long,bne_iff_ne]
  exact and_iff_right (by omega)

variable {f : Copy} {k : Key Char} {p : Placement}

theorem shortLetters (h : Correct f k p) : ∀ q ∈ name, k (f q.1) = q.2 :=
  fun q u => h.1 q (List.mem_append_left _ u)

theorem longLetters (h : Correct f k p) : ∀ q ∈ glyphs p, k (f q.1) = q.2 := by
  rw [← spell]
  exact fun q u => h.1 q (List.mem_append_right _ u)

def charAt (i : Nat) := "ALFREDENEUMAN".toList.getD (i-1) ' '

theorem projection (h : Correct f k p) (l : Char) :
    project k l (short.map f) = (short.filter (fun i => decide (charAt i = l))).map f := by
  rw [project,List.filter_map]
  apply congrArg (List.map f)
  apply List.filter_congr
  intro i hi
  have entry : ∀ j ∈ short, (j,charAt j) ∈ name := by decide +kernel
  have r : k (f i) = charAt i := shortLetters h _ (entry i hi)
  simp [r]

theorem force (h : Correct f k p) (l : Char) (a b : Nat)
    (adjacent : List.IsInfix [a,b] (short.filter fun i => decide (charAt i = l)))
    (eq : f a = f b) (i : Nat) (hi : i ∈ long) (hl : k (f i) = l) : f i = f a := by
  apply doubled (h.2 l)
  · left
    rw [projection h]
    simpa only [List.map_cons,List.map_nil,← eq] using adjacent.map f
  · right
    exact List.mem_filter.mpr ⟨List.mem_map_of_mem hi,decide_eq_true hl⟩

end Zodiac.Misprint
