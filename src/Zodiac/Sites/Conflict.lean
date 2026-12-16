import Zodiac.Sites.Geometry
import Zodiac.Sites.Questions
import Zodiac.Repairs.Before
import Zodiac.Covering.Examples

namespace Zodiac.Sites

open Rotation Clues Covering Partial

def starts (k : Key Char) (w : Word) :=
  (List.range (z32.length + 1 - w.length)).filter fun j =>
    ((z32.drop j).zip w).all fun q => q.2 == '.' || Repairs.penaltyAt k q == 0

def attempt (k : Key Char) (op : Edit) (site : Nat) :=
  let (a,b) := pair op site
  (starts k a).any fun r =>
    (starts k b).any fun i => r + a.length ≤ i || i + b.length ≤ r

def alone (k : Key Char) (op : Edit) (site : Nat) :=
  (List.range 13).all fun i => i == site || !(attempt k op i)

theorem start {k j : Key Char} {w : Word} {n : Nat} {m : Mask}
    (hj : Repairs.Completion k j) (ok : Matches j m) (size : n+w.length ≤ z32.length)
    (sub : ∀ q ∈ (z32.drop n).zip w, q.2 ≠ '.' → q ∈ m) : n ∈ starts k w := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),List.all_eq_true.mpr ?_⟩
  rintro ⟨s,a⟩ h
  by_cases eq : a = '.'
  · simp [eq]
  have same : j s = a := ok (s,a) (sub (s,a) h eq)
  have le := Repairs.each hj (s,a) (List.mem_of_mem_drop (List.of_mem_zip h).1)
  simp [same] at le
  simp [le]

theorem tries {k : Key Char} {op : Edit} {site : Nat}
    (small : site < 13) (h : Admits k op site) : attempt k op site := by
  obtain ⟨⟨r,i⟩,hp,j,eq,ok,cycles,_⟩ := h
  have hj : Repairs.Completion k j := ⟨cycles,List.map_inj_left.mp eq⟩
  obtain ⟨hr,hi,la,lb,disjoint⟩ := ((full op site small).2.2 _).mp hp
  simp only at la lb hr hi disjoint
  have left : r-1 ∈ starts k (pair op site).1 := by
    apply start hj ok (by omega)
    exact fun _ mem ne => List.mem_filter.mpr ⟨List.mem_append_left _ mem,bne_iff_ne.mpr ne⟩
  have right : i-1 ∈ starts k (pair op site).2 := by
    apply start hj ok (by omega)
    exact fun _ mem ne => List.mem_filter.mpr ⟨List.mem_append_right _ mem,bne_iff_ne.mpr ne⟩
  unfold attempt
  refine List.any_eq_true.mpr ⟨r-1,left,List.any_eq_true.mpr ⟨i-1,right,?_⟩⟩
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  change r-1 + (pair op site).1.length ≤ i-1 ∨ i-1 + (pair op site).2.length ≤ r-1
  omega

theorem single {k : Key Char} {op : Edit} {site : Nat} (h : alone k op site) :
    ∀ i < 13, Admits k op i → i = site := by
  intro i hi good
  have force := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simpa [tries hi good] using force

end Zodiac.Sites
