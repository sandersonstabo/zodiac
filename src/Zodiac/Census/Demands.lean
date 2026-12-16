import Zodiac.Census.Cells

namespace Zodiac.Census

open Rotation Runs Counting Window Inverse Terms Projection Amend Omission
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

abbrev Goal := Bool × Char

variable {g : Deck} {ds : List Goal} {d : Goal}

def scope (d : Goal) := if d.1 then signs.take 6 else signs

def hit (d : Goal) (k : Key Char) := d.2 ∈ (scope d).map k

def avoid (d : Goal) (g : Deck) : Deck := fun s =>
  if s ∈ scope d then (g s).filter (· != d.2) else g s

def marks (ds : List Goal) (g : Deck) (k : Key Char) :=
  chosen g k ∧ ∀ d ∈ ds, hit d k

def parallel : List Goal → Deck → Bool
  | [],g => uniform [] (boxes g)
  | d :: ds,g => parallel ds g && parallel ds (avoid d g)

def number : List Goal → Deck → Nat
  | [],g => paths [] (boxes g)
  | d :: ds,g => number ds g - number ds (avoid d g)

theorem away : chosen (avoid d g) k ↔ chosen g k ∧ ¬hit d k := by
  constructor
  · rintro ⟨nd,all⟩
    refine ⟨⟨nd,fun s m => ?_⟩,?_⟩
    · have h := all s m
      unfold avoid at h
      split at h
      · exact (List.mem_filter.mp h).1
      exact h
    intro yes
    obtain ⟨s,hs,eq⟩ := List.mem_map.mp yes
    have sub : scope d ⊆ signs := by unfold scope;split;exact List.take_subset _ _;exact List.Subset.refl _
    have h := all s (sub hs)
    simp [avoid,hs,eq] at h
  rintro ⟨⟨nd,all⟩,no⟩
  refine ⟨nd,fun s m => ?_⟩
  unfold avoid
  split
  next h =>
    exact List.mem_filter.mpr ⟨all _ m,bne_iff_ne.mpr fun e => no (List.mem_map.mpr ⟨s,h,e⟩)⟩
  exact all _ m

theorem enumerated (ok : parallel ds g) : Counts (marks ds g) (number ds g) := by
  induction ds generalizing g with
  | nil =>
    apply (cells (g := g) ok).cast
    intro k
    simp [marks]
  | cons d ds ih =>
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ok
    have sub (k : Key Char) (h : marks ds (avoid d g) k) : marks ds g k := ⟨(away.mp h.1).1,h.2⟩
    apply ((ih one).sub (ih two) sub).cast
    intro k
    simp only [marks,away,List.forall_mem_cons]
    grind

theorem counted (h : parallel ds g ∧ number ds g = n) : Counts (marks ds g) n :=
  (enumerated h.1).adjust h.2

end Zodiac.Census
