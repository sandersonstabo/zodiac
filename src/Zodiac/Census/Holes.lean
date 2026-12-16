import Zodiac.Census.Exhausted
import Zodiac.Census.Cuts

namespace Zodiac.Census

open Rotation Runs Counting Window Inverse Terms Projection Amend Omission
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

def rejected (pad extend : Bool) (k : Key Char) :=
  onlyC pad extend k ∧ ¬ nearby pad extend (z13.map k)

def reopened (pad extend : Bool) (k : Key Char) :=
  rejected pad extend k ∧ mid k

theorem dried (h : drained pad extend k) : onlyC pad extend k ∧ ¬ room pad k := by
  obtain ⟨b,nh,s⟩ := h
  have m : 'C' ∈ lone pad := by cases pad <;> decide +kernel
  refine ⟨⟨b,s.1 m,nh⟩,?_⟩
  rintro ⟨c,l,_,absent⟩
  exact absent (s.1 l)

theorem forcedStuck (h : rejected pad extend k) : stuck pad extend k := by
  obtain ⟨⟨⟨b,d⟩,_,nh⟩,no⟩ := h
  have away := noCMove b d no nh
  exact ⟨⟨⟨b,d⟩,nh,forcedSmall b d no nh⟩,fun x => away (.inr (.inr (.inl x))),
    fun x => away (.inr (.inr (.inr (.inl x))))⟩

theorem omittedO (h : drained pad extend k) (no : 'O' ∉ signs.map k) : stuck pad extend k := by
  have free (s : Char) (m : s ∈ signs) : k s ≠ 'O' := fun eq => no (List.mem_map.mpr ⟨s,m,eq⟩)
  exact ⟨h,free 'M' (by decide +kernel),free '[' (by decide +kernel)⟩

theorem outsideO (h : stuck pad extend k) : 'O' ∉ root k ↔ 'O' ∉ signs.map k := by
  have eq : signs.map k = root k ++ [k 'M',k '['] := rfl
  rw [eq]
  simp [Ne.symm h.2.1,Ne.symm h.2.2]

theorem byC (h : stuck pad extend k) : changedC pad k ↔ earlyCut pad extend k := by
  have nh := h.1.2.1
  have notM : k 'M' ≠ 'H' := fun eq => nh (List.mem_map.mpr ⟨'M',by decide +kernel,eq⟩)
  have notE : k 'E' ≠ 'H' := fun eq => nh (List.mem_map.mpr ⟨'E',by decide +kernel,eq⟩)
  have here := h.1.2.2.2
  have free := (dried h.1).2
  simp only [changedC,sideRoom,earlyCut,narrowCut,outsideO h]
  obtain ⟨a,m,u⟩ := h
  grind

theorem byH (h : stuck pad extend k) : changedH pad extend k ↔ lateCut pad extend k := by
  have c := (dried h.1).1.2.1
  have free := (dried h.1).2
  have seen := h.1.2.2.2
  constructor
  · rintro (miss|⟨e,n,z,_,_,soft,rest⟩)
    · exact (miss c).elim
    exact ⟨h.1,e,n,z,soft,(outsideO h).mp ((rest.resolve_left free).resolve_left (not_not_intro seen))⟩
  rintro ⟨_,e,n,z,soft,absent⟩
  have spare := remaining h.1.1.1 h.1.2.2 e z _ (.head _)
  have noK : k 'K' ≠ 'S' := fun eq => spare (by rw [eq];decide +kernel)
  refine .inr ⟨e,n,z,?_,noK,soft,.inr (.inr ((outsideO h).mpr absent))⟩
  intro six
  have req := h.1.1.1.1.2.2.2
  rw [six] at req
  rw [← List.map_take] at req
  exact (spare (req (List.mem_map.mpr ⟨'K',by decide +kernel,rfl⟩))).elim

theorem cuts (h : stuck pad extend k) :
    nearby pad extend (z13.map k) ↔ earlyCut pad extend k ∨ lateCut pad extend k := by
  obtain ⟨⟨b,d⟩,seen,_⟩ := (dried h.1).1
  rw [fullRule,← byC h,← byH h,changedD]
  grind

theorem earlySide (e : earlyCut pad extend k) : stuck pad extend k :=
  omittedO e.1.1 e.1.2.2

theorem lateSide (v : lateCut pad extend k) : stuck pad extend k :=
  omittedO v.1 v.2.2.2.2.2

theorem apartCuts (e : earlyCut pad extend k) (v : lateCut pad extend k) : False := by
  have skip := remaining v.1.1.1 v.1.2.2 v.2.1 v.2.2.2.1 (k '[') (by simp)
  exact skip (by rw [e.2];decide +kernel)

end Zodiac.Census
