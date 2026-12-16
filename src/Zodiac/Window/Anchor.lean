import Zodiac.Window.Open
import Zodiac.Planting.Sums

namespace Zodiac.Window

open Rotation Runs Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {x v : Word}

open Marginal.Coincidence (room total)

def bonus (extend : Bool) := if extend then "LPW".toList else "LP".toList
def anchor (extend : Bool) := signs ++ bonus extend

def holdsStart (extend : Bool) (f : Key Char) :=
  f 'C' = f 'A' ∧ f 'L' = f 'N' ∧ f 'P' = f '0' ∧ (extend = true → f 'W' = f 'K')

def shares (extend : Bool) (k f : Key Char) :=
  signs.map f = signs.map k ∧ holdsStart extend f

def between (pad : Bool) (p : SizeProfile) :=
  (∀ a, sharedSize pad a ≤ p a) ∧ (∀ a, p a ≤ 7)

theorem monotone : between pad (small pad) ∧ between pad (large pad) ∧ between pad (sharedSize pad) := by
  have bound (p : SizeProfile) (h : older p) (c : Char) : profile pad p c ≤ 7 := by
    have size : p c ≤ 7 := by
      rcases h with rfl|rfl
      · by_cases yes : c ∈ Lapses.key.map Prod.snd
        · have all : ∀ a ∈ (Lapses.key.map Prod.snd).eraseDups, early a ≤ 7 := by decide +kernel
          exact all _ (List.mem_eraseDups.mpr yes)
        rw [early,List.count_eq_zero_of_not_mem yes]
        decide
      by_cases yes : c ∈ Capacities.later.map Prod.snd
      · have all : ∀ a ∈ (Capacities.later.map Prod.snd).eraseDups, late a ≤ 7 := by decide +kernel
        exact all _ (List.mem_eraseDups.mpr yes)
      rw [late,List.count_eq_zero_of_not_mem yes]
      decide
    cases pad <;> simp [profile,size] <;> omega
  exact ⟨⟨fun _ => Nat.min_le_left _ _, bound _ (.inl rfl)⟩,
    ⟨fun _ => Nat.min_le_right _ _,bound _ (.inr rfl)⟩,
    ⟨fun _ => Nat.le_refl _,fun a => Nat.le_trans (Nat.min_le_left _ _) (bound _ (.inl rfl) a)⟩⟩

theorem supplies (h : between pad p) : 49 ≤ total p := by
  have size : 49 ≤ total (sharedSize pad) := by cases pad <;> decide +kernel
  have step (xs : Word) : (xs.map (sharedSize pad)).sum ≤ (xs.map p).sum := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons a xs ih => exact Nat.add_le_add (h.1 a) ih
  exact Nat.le_trans size (step _)

theorem simpleOf (nd : (signs.map k).Nodup) : simple k :=
  fun a ha b hb => Planting.injection nd ((signsSeen a).mpr ha) ((signsSeen b).mpr hb)

theorem makesRun (h : holdsStart extend k) : run k 0 25 (width extend) := by
  obtain ⟨a,l,p,w⟩ := h
  refine ⟨by cases extend <;> decide +kernel,by cases extend <;> decide +kernel,?_⟩
  intro i hi
  have small : i ≤ 5 := by cases extend <;> simp [width] at hi <;> omega
  have j : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases j with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a.symm
  · rfl
  · exact l.symm
  · rfl
  · exact p.symm
  exact (w (by cases extend <;> simp [width] at *)).symm

theorem portion (h : holdsStart extend k) :
    (bonus extend).map k = ((signs.map k).drop 1).take (leadingCount extend-1) := by
  obtain ⟨-,l,p,w⟩ := h
  cases extend
  · change [k 'L',k 'P'] = [k 'N',k '0']
    rw [l,p]
  change [k 'L',k 'P',k 'W'] = [k 'N',k '0',k 'K']
  rw [l,p,w rfl]

theorem startsRoom (bp : between pad p) (h : basic pad extend (signs.map k))
    (hs : holdsStart extend k) : room p (anchor extend) k := by
  obtain ⟨-,nd,good,multi⟩ := h
  have alpha : useBoth pad ⊆ Partial.alphabet := by cases pad <;> decide +kernel
  have extra : (bonus extend).map k ⊆ (signs.map k).take (leadingCount extend) := by
    rw [portion hs]
    cases extend
    · change [k 'N',k '0'] ⊆ [k 'A',k 'N',k '0']
      simp
    change [k 'N',k '0',k 'K'] ⊆ [k 'A',k 'N',k '0',k 'K']
    simp
  have sub : (bonus extend).map k ⊆ signs.map k := fun _ h => List.take_subset _ _ (extra h)
  have nd' : ((bonus extend).map k).Nodup := by
    rw [portion hs]
    exact (List.take_sublist _ _).nodup ((List.drop_sublist _ _).nodup nd)
  rw [room,anchor,List.map_append]
  constructor
  · intro a ha
    refine alpha (good ?_)
    rcases List.mem_append.mp ha with u|v
    · exact u
    exact sub v
  intro a
  rw [List.count_append]
  have low := bp.1 a
  unfold sharedSize at low
  by_cases b : a ∈ (bonus extend).map k
  · have pair := (allowed pad _ (alpha (good (sub b)))).2.1.mp (multi (extra b))
    have l := List.nodup_iff_count.mp nd a
    have r := List.nodup_iff_count.mp nd' a
    omega
  rw [List.count_eq_zero_of_not_mem b,Nat.add_zero]
  by_cases s : a ∈ signs.map k
  · have one := (allowed pad _ (alpha (good s))).1.mp (good s)
    have l := List.nodup_iff_count.mp nd a
    omega
  simp [List.count_eq_zero_of_not_mem s]

end Zodiac.Window
