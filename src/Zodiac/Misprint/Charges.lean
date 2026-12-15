import Zodiac.Misprint.Reading

namespace Zodiac.Misprint

open Rotation

def choose (x y stop : Nat) (other : Bool) :=
  if other then if y = stop then x else y else if x = stop then y else x

def aSite (p : Placement) := choose (14+p.1) (17+p.1) 22
def nSite (p : Placement) := choose (18+p.1) (14+p.2) 23
def eSite (p : Placement) := 17+p.2
def tip (other : Bool) := if other then 9 else 5

theorem choose_ok {x y t : Nat} (h : x ≠ y) (s : Bool) :
    (choose x y t s = x ∨ choose x y t s = y) ∧ choose x y t s ≠ t := by
  unfold choose
  split <;> split <;> omega

theorem a_ok (p : Placement) (s : Bool) :
    (aSite p s = 14+p.1 ∨ aSite p s = 17+p.1) ∧ aSite p s ≠ 22 :=
  choose_ok (by omega) s

theorem n_ok {p : Placement} (hp : layout p) (s : Bool) :
    (nSite p s = 18+p.1 ∨ nSite p s = 14+p.2) ∧ nSite p s ≠ 23 :=
  choose_ok (by unfold layout at hp; omega) s

theorem rare : ∀ i ∈ long, (original i = 'A' → i = 22) ∧ (original i = 'M' → i = 23) ∧
    original i ≠ '0' := by decide +kernel

variable {f : Copy} {k : Key Char} {p : Placement}

def Hit (f : Copy) (xs : List Nat) := ∃ i ∈ xs, i ∈ mistakes f

theorem mismatch (h : Correct f k p) : Hit f [3,11] := by
  have a : k (f 3) = 'F' := shortLetters h (3,'F') (by decide)
  have b : k (f 11) = 'M' := shortLetters h (11,'M') (by decide)
  by_cases t : f 3 = original 3
  · refine ⟨11,by decide,(wrong (by decide)).mpr ?_⟩
    intro u
    rw [t,show original 3 = original 11 by decide,← u,b] at a
    contradiction
  · exact ⟨3,by decide,(wrong (by decide)).mpr t⟩

theorem hit (h : Correct f k p) {a b i : Nat} {l : Char}
    (ha : a ∈ short) (hb : b ∈ short) (hi : i ∈ long)
    (adjacent : List.IsInfix [a,b] (short.filter fun j => decide (charAt j = l)))
    (eq : original a = original b) (diff : original i ≠ original a)
    (hl : k (f i) = l) : Hit f [a,b,i] := by
  rw [mem_short] at ha hb
  have bounds := mem_long.mp hi
  by_cases x : f a = original a
  · by_cases y : f b = original b
    · have z := force h l a b adjacent (by rw [x,y,eq]) i hi hl
      refine ⟨i,by simp,(wrong (by omega)).mpr ?_⟩
      rw [z,x]
      exact Ne.symm diff
    · exact ⟨b,by simp,(wrong (by omega)).mpr y⟩
  · exact ⟨a,by simp,(wrong (by omega)).mpr x⟩

theorem a_hit (h : Correct f k p) (hp : layout p) (s : Bool) : Hit f [1,12,aSite p s] := by
  obtain ⟨e,t⟩ := a_ok p s
  have hi : aSite p s ∈ long := mem_long.mpr (by unfold layout at hp; omega)
  refine hit h (l := 'A') (by decide) (by decide) hi (by decide) (by decide) ?_ ?_
  · exact fun w => t ((rare _ hi).1 w)
  · apply longLetters h (aSite p s,'A')
    rcases e with e|e <;> simp [glyphs,e]

theorem n_hit (h : Correct f k p) (hp : layout p) (s : Bool) : Hit f [8,13,nSite p s] := by
  obtain ⟨e,t⟩ := n_ok hp s
  have hi : nSite p s ∈ long := mem_long.mpr (by unfold layout at hp; omega)
  refine hit h (l := 'N') (by decide) (by decide) hi (by decide) (by decide) ?_ ?_
  · exact fun w => t ((rare _ hi).2.1 w)
  · apply longLetters h (nSite p s,'N')
    rcases e with e|e <;> simp [glyphs,e]

theorem e_read (h : Correct f k p) : k (f (eSite p)) = 'E' := by
  apply longLetters h (eSite p,'E')
  simp [glyphs,eSite]

theorem e_long (hp : layout p) : eSite p ∈ long :=
  mem_long.mpr (by unfold eSite; unfold layout at hp; omega)

theorem e_hit (h : Correct f k p) (hp : layout p) (s : Bool) : Hit f [tip s,7,eSite p] := by
  cases s
  · exact hit h (by decide) (by decide) (e_long hp) (by decide) (by decide)
      (rare _ (e_long hp)).2.2 (e_read h)
  · obtain ⟨i,hi,t⟩ := hit h (a := 7) (b := 9) (by decide) (by decide) (e_long hp)
      (by decide) (by decide) (rare _ (e_long hp)).2.2 (e_read h)
    exact ⟨i,by simp [tip] at hi ⊢; grind⟩

end Zodiac.Misprint
