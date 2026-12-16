import Zodiac.Census.Demands

namespace Zodiac.Census

open Rotation Runs Counting Window Inverse Terms Projection Amend Omission
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

variable {g : Deck} {s : Char} {fresh : Bool}

def permit (pad extend fresh : Bool) : Deck := fun s =>
  (useBoth pad).filter fun c => decide ((s = 'A' → c ∈ long) ∧
    (s ∈ signs.take (leadingCount extend) → c ∈ multiple ∧ (fresh = true → c ≠ 'D')))

def restrict (g : Deck) (s b : Char) : Deck := fun a =>
  if s = a then (g a).filter (· == b) else g a

def forbid (g : Deck) (s b : Char) : Deck := fun a =>
  if s = a then (g a).filter (· != b) else g a

theorem permitted : chosen (permit pad extend fresh) k ↔
    base pad extend k ∧ (fresh = true → openD extend k) := by
  have mem : ∀ s c, c ∈ permit pad extend fresh s ↔ c ∈ useBoth pad ∧
      (s = 'A' → c ∈ long) ∧
      (s ∈ signs.take (leadingCount extend) → c ∈ multiple ∧ (fresh = true → c ≠ 'D')) := by
    simp only [permit,List.mem_filter,decide_eq_true_eq]
    exact fun _ _ => trivial
  constructor
  · rintro ⟨nd,all⟩
    have h (s : Char) (hs : s ∈ signs) := (mem _ _).mp (all s hs)
    have part (s : Char) (hs : s ∈ signs.take (leadingCount extend)) :=
      (h s (List.take_subset _ _ hs)).2.2 hs
    refine ⟨⟨⟨rfl,nd,?_,?_⟩,(h 'A' (by decide +kernel)).2.1 rfl⟩,?_⟩
    · intro c m
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp m
      exact (h s hs).1
    · rw [← List.map_take]
      intro c m
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp m
      exact (part s hs).1
    intro yes
    unfold openD
    rw [← List.map_take]
    intro seen
    obtain ⟨s,hs,eq⟩ := List.mem_map.mp seen
    exact (part s hs).2 yes eq
  rintro ⟨h,extra⟩
  refine ⟨h.1.2.1,fun s hs => (mem _ _).mpr ⟨h.1.2.2.1 (List.mem_map_of_mem hs),?_,?_⟩⟩
  · rintro rfl
    exact h.2
  intro m
  have seen : k s ∈ (signs.map k).take (leadingCount extend) := by
    rw [← List.map_take];exact List.mem_map_of_mem m
  exact ⟨h.1.2.2.2 seen,fun yes eq => extra yes (eq ▸ seen)⟩

theorem restricted (hs : s ∈ signs) :
    chosen (restrict g s b) k ↔ chosen g k ∧ k s = b := by
  constructor
  · rintro ⟨nd,all⟩
    have one := all s hs
    simp [restrict] at one
    refine ⟨⟨nd,fun a ha => ?_⟩,one.2⟩
    have sel := all a ha
    unfold restrict at sel
    split at sel
    · exact (List.mem_filter.mp sel).1
    exact sel
  rintro ⟨⟨nd,all⟩,eq⟩
  refine ⟨nd,fun a ha => ?_⟩
  by_cases h : s = a
  · subst a; simp [restrict];exact ⟨all s hs,eq⟩
  simpa [restrict,h] using all a ha

theorem forbidden (hs : s ∈ signs) :
    chosen (forbid g s b) k ↔ chosen g k ∧ k s ≠ b := by
  constructor
  · rintro ⟨nd,all⟩
    have one := all s hs
    simp [forbid] at one
    refine ⟨⟨nd,fun a ha => ?_⟩,one.2⟩
    have sel := all a ha
    unfold forbid at sel
    split at sel
    · exact (List.mem_filter.mp sel).1
    exact sel
  rintro ⟨⟨nd,all⟩,eq⟩
  refine ⟨nd,fun a ha => ?_⟩
  by_cases h : s = a
  · subst a; simp [forbid,eq,all s hs]
  simpa [forbid,h] using all a ha

theorem absentAll : chosen (avoid (false,b) g) k ↔ chosen g k ∧ b ∉ signs.map k := away
theorem absentRoot : chosen (avoid (true,b) g) k ↔ chosen g k ∧ b ∉ root k := away

theorem requireAll {ds : List Goal} :
    marks ((false,b) :: ds) g k ↔ b ∈ signs.map k ∧ marks ds g k := by
  simp only [marks,List.forall_mem_cons]
  exact ⟨fun ⟨v,m,x⟩ => ⟨m,v,x⟩,fun ⟨m,v,x⟩ => ⟨v,m,x⟩⟩

theorem requireRoot {ds : List Goal} :
    marks ((true,b) :: ds) g k ↔ b ∈ root k ∧ marks ds g k := by
  simp only [marks,List.forall_mem_cons]
  exact ⟨fun ⟨v,m,x⟩ => ⟨m,v,x⟩,fun ⟨m,v,x⟩ => ⟨v,m,x⟩⟩

theorem unmarked : marks [] g k ↔ chosen g k := by simp [marks]

end Zodiac.Census
