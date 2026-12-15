import Zodiac.Misprint.Minimum
import Zodiac.Misprint.Patterns

namespace Zodiac.Misprint

open Rotation

def patch (p : Placement) (a n m e i : Nat) : Char :=
  if i = a then original (if a = 1 then 17+p.1 else 14+p.1)
  else if i = n then 'P'
  else if i = m then
    let first := p.2 = 2 ∨ p.1 < p.2
    original (if (m = 8) ↔ first then 14+p.2 else 18+p.1)
  else if i = e then if e = 7 then original (eSite p) else '0'
  else original i

def filler : Char → Char
  | 'C' => 'G'
  | '9' => 'J'
  | 'O' => 'V'
  | _ => 'B'

def book (p : Placement) (f : Copy) :=
  (name ++ words p).map fun t => (f t.1,t.2)

def assign (p : Placement) (f : Copy) : Key Char := fun c =>
  ((book p f).lookup c).getD (filler c)

def verifies (x y : Word) : Bool :=
  let circle := (y ++ x).eraseDups
  decide (circle.Nodup ∧ List.IsInfix x (copies circle 3) ∧ List.IsInfix y (copies circle 3))

def actual (f : Copy) (k : Key Char) := (((short ++ long).map f).map k).eraseDups

def test (p : Placement) (f : Copy) (k : Key Char) (changes : List Nat) :=
  let x := short.map f
  let y := long.map f
  (name ++ words p).all (fun s => k (f s.1) == s.2) &&
  (actual f k).all (fun l => verifies (project k l x) (project k l y)) &&
  (short ++ long).all (fun i => decide (f i ∈ z13 ++ z32 ∧ k (f i) ∈ "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList)) &&
  decide (changes.Nodup ∧ (mistakes f).length = changes.length) &&
  changes.all (fun i => decide (i ∈ mistakes f))

def works (p : Placement) (a n m e : Nat) :=
  let f := patch p a n m e
  test p f (assign p f) [a,n,m,e]

theorem correct {p : Placement} {f : Copy} {k : Key Char} {is : List Nat}
    (valid : test p f k is = true) : Correct f k p ∧ Within f k ∧ (mistakes f).Perm is := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨printed,passed⟩,inside⟩,⟨nd,len⟩⟩,sub⟩ := valid
  refine ⟨⟨printed,?_⟩,inside,exact_of_subset nd (uniquePositions f) (fun {i} hi => sub i hi) (by omega)⟩
  intro l
  by_cases present : l ∈ actual f k
  · have check := passed l present
    simp only [verifies,decide_eq_true_eq] at check
    exact ⟨_,check.1,⟨3,check.2.1⟩,⟨3,check.2.2⟩⟩
  · have empty (xs : List Nat) (inlist : xs ⊆ short ++ long) : project k l (xs.map f) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro c hc
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
      have ne : k (f i) ≠ l := fun e => present
        (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨f i,List.mem_map_of_mem (inlist hi),e⟩))
      simp [ne]
    rw [empty short (fun _ hi => List.mem_append_left _ hi),
        empty long (fun _ hi => List.mem_append_right _ hi)]
    exact ⟨[],by simp,⟨0,[],[],rfl⟩,⟨0,[],[],rfl⟩⟩


def scenarios (p : Placement) := if p.2 = 11 ∨ p.2 = 12 then [eSite p,7] else [eSite p]

end Zodiac.Misprint
