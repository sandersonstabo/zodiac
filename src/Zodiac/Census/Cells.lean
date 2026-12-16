import Zodiac.Census.Boxes

namespace Zodiac.Census

open Rotation Runs Counting Window Inverse Terms Projection Amend Omission
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

abbrev Deck := Char → Word

variable {g : Deck}

def chosen (g : Deck) (k : Key Char) :=
  (signs.map k).Nodup ∧ ∀ s ∈ signs, k s ∈ g s

def fixedValues (g : Deck) :=
  signs.filterMap fun s => if (g s).length = 1 then (g s).head? else none

def trim (g : Deck) : Deck := fun s =>
  if (g s).length = 1 then g s else (g s).filter fun c => !(fixedValues g).contains c

def boxes (g : Deck) := signs.map (trim g)

theorem boxed (w : Word) (k : Key Char) (g : Deck) :
    respects (w.map g) (w.map k) ↔ ∀ s ∈ w, k s ∈ g s := by
  induction w with
  | nil => simp [respects]
  | cons s w ih => simp [respects,ih]

theorem normalized : chosen (trim g) k ↔ chosen g k := by
  constructor
  · rintro ⟨nd,m⟩
    refine ⟨nd,fun s h => ?_⟩
    have sel := m _ h
    unfold trim at sel
    split at sel
    · exact sel
    exact (List.mem_filter.mp sel).1
  rintro ⟨nd,m⟩
  refine ⟨nd,fun s h => ?_⟩
  unfold trim
  split
  · exact m _ h
  next no =>
    refine List.mem_filter.mpr ⟨m _ h,?_⟩
    simp
    intro hit
    obtain ⟨a,ha,eq⟩ := List.mem_filterMap.mp hit
    split at eq
    next single =>
      have key : k a = k s := by
        have mem := m a ha
        rcases List.length_eq_one_iff.mp single with ⟨c,one⟩
        simp [one] at mem eq
        exact mem.trans eq
      have same := simpleOf nd a ((signsSeen _).mp ha) s ((signsSeen _).mp h) key
      exact no (same ▸ single)
    contradiction

theorem cells (ok : uniform [] (boxes g)) : Counts (chosen g) (paths [] (boxes g)) := by
  have theoremSize := cardinal (u := []) ok rfl (by simp)
  refine ⟨_,theoremSize,?_,?_⟩
  · intro v z
    rw [selectedLength z.2,boxes,List.length_map]
    rfl
  intro k
  unfold selections boxes
  rw [boxed]
  exact normalized

end Zodiac.Census
