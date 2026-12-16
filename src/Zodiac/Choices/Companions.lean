import Zodiac.Choices.Statements
import Zodiac.Covering.Minimum

namespace Zodiac.Choices

open Covering

def others : List Example :=
  [((17,11),"FRGDBCJC"),((14,21),"FCGHBDJD"),((15,27),"FICCBRGA"),
   ((15,26),"FNHHBRGA"),((15,25),"FCEEBRGA"),((15,7),"CRFABSHN"),
   ((15,24),"HHFSBRGA")].map (fun (p,s) => (p,s.toList)) ++ examples.drop 7

def alternatives (p : Spot) : List Example :=
  if possible p then others.filter fun t => fits (sample t) (pins p) else []

def allowed (p : Spot) (t : Example) := groups.any fun g => g.contains p && g.contains t.1

set_option maxRecDepth 8192
set_option maxHeartbeats 100000000

theorem tests : others.length = 22 ∧ others.Nodup ∧ others.all admissibleExample = true :=
  by decide +kernel

theorem limits : ∀ p ∈ spots, (alternatives p).length ≤ 1 ∧
    ((alternatives p).isEmpty = false → ∀ t ∈ supported p, allowed p t = true) := by
  decide +kernel

theorem necessary {ps : List Spot} (h : Covers ps) :
    others ⊆ ps.flatMap alternatives := by
  intro t ht
  obtain ⟨mem,ok⟩ := certified (List.all_eq_true.mp tests.2.2 _ ht)
  obtain ⟨p,hp,found⟩ := h.2 _ ⟨_,mem,ok⟩
  obtain ⟨_,yes,valid⟩ := ready found
  exact List.mem_flatMap.mpr ⟨p,hp,by simp [alternatives,valid,ht,fits_iff,yes]⟩

theorem capacity (ps : List Spot) (sub : ps ⊆ spots) :
    (ps.flatMap alternatives).length ≤ ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have a := (limits p (sub (by simp))).1
    have b := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem every {ps : List Spot} (h : Covers ps) (len : ps.length = 22) {p : Spot} (mem : p ∈ ps) :
    (alternatives p).isEmpty = false := by
  obtain ⟨u,v,eq⟩ := List.mem_iff_append.mp mem
  have first : u ⊆ spots := fun _ a => h.1 (eq.symm ▸ List.mem_append_left _ a)
  have last : v ⊆ spots := fun _ a =>
    h.1 (eq.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ a))
  have l := capacity _ first
  have r := capacity _ last
  have n := tests.2.1.length_le_of_subset (necessary h)
  rw [tests.1,eq,List.flatMap_append,List.flatMap_cons,List.length_append,List.length_append] at n
  rw [eq,List.length_append,List.length_cons] at len
  cases e : alternatives p with
  | nil => rw [e,List.length_nil] at n; omega
  | cons => rfl

end Zodiac.Choices
