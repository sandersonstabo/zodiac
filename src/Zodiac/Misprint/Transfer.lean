import Zodiac.Misprint.Implications
import Zodiac.Misprint.Restriction

namespace Zodiac.Misprint

variable {p : Placement} {f : Copy} {k : Key Char}

theorem intact (hp : layout p) (h : Realized p f k) (i : Nat) (hi : i ∈ long)
    (ne : i ≠ 17+p.2) : f i = original i :=
  List.map_inj_left.mp (outside h.1 hp h.2) i (List.mem_filter.mpr ⟨hi,bne_iff_ne.mpr ne⟩)

theorem fromTable (hp : layout p) (h : Realized p f k) :
    ∀ q ∈ tabulate p, k q.1 = q.2 := by
  intro q hq
  rcases List.mem_append.mp hq with j|j
  · exact (stable h.1 hp h.2 _ j).1
  obtain ⟨⟨i,v⟩,mem,rfl⟩ := List.mem_map.mp j
  obtain ⟨known,n⟩ := List.mem_filter.mp mem
  have r : k (f i) = v := longLetters h.1 _ known
  rw [intact hp h i (inBounds hp _ known) (bne_iff_ne.mp n)] at r
  exact r

theorem predicted (hp : layout p) (h : Realized p f k) (i : Nat) (hi : i ∈ long)
    (c : Char) (eq : resolve p i = some c) : k (f i) = c := by
  unfold resolve at eq
  split at eq
  next matched =>
    subst i
    exact (e_read h.1).trans (Option.some.inj eq)
  next ne =>
    rw [intact hp h i hi ne]
    cases fact : (tabulate p).find? (fun q => original i == q.1) with
    | none => simp [fact] at eq
    | some q =>
      rw [fact,Option.map_some] at eq
      have trueFact := List.find?_some fact
      have x : original i = q.1 := beq_iff_eq.mp trueFact
      rw [x,fromTable hp h q (List.mem_of_find?_eq_some fact),Option.some.inj eq]

end Zodiac.Misprint
