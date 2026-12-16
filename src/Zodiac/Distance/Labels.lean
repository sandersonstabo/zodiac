import Zodiac.Distance.Statements
import Zodiac.Panel.Words
import Zodiac.Orders.Population

namespace Zodiac.Distance

open Rotation Orders Symmetry Counting

theorem labelings : Labelings := by
  intro xs pool nd good
  induction xs generalizing pool with
  | nil =>
    apply (Size.single ([] : Word)).transport
    intro w
    constructor
    · rintro rfl
      exact ⟨id,by simp [injects],rfl⟩
    rintro ⟨_,_,rfl⟩
    rfl
  | cons x xs ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    let step := fun a => Draw xs (injects xs (pool.erase a))
    have sizes (a : Char) (ha : a ∈ pool) : Size (step a) (falling (pool.length-1) xs.length) := by
      have count := ih (pool.erase a) unique (good.erase a)
      rwa [List.length_erase_of_mem ha] at count
    have combined := Size.constant good (fun a w => ∃ u, step a u ∧ a::u = w)
      (fun a ha => Panel.attach a (sizes _ ha))
      (by rintro a _ b _ _ ⟨v,_,rfl⟩ ⟨t,_,eq⟩; exact (List.cons.inj eq).1.symm)
    simp only [List.length_cons,falling]
    apply combined.transport
    intro w
    constructor
    · rintro ⟨a,ha,_,⟨k,⟨inside,distinct⟩,rfl⟩,rfl⟩
      let j := fun c => if c = x then a else k c
      have onRest (i : Char) (hi : i ∈ xs) : j i = k i := ite_eq_right (by rintro rfl; contradiction)
      have rest (i : Char) (hi : i ∈ xs) : j i ≠ a ∧ j i ∈ pool := by
        rw [onRest i hi]
        exact good.mem_erase_iff.mp (inside _ hi)
      have head : j x = a := ite_eq_left rfl
      refine ⟨j,⟨?_,?_⟩,by rw [List.map_cons,head,List.map_congr_left onRest]⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|tail
        · rwa [head]
        exact (rest _ tail).2
      intro y hy z hz eq
      rcases List.mem_cons.mp hy with rfl|p <;> rcases List.mem_cons.mp hz with rfl|q
      · rfl
      · exact False.elim ((rest _ q).1 (eq.symm.trans head))
      · exact False.elim ((rest _ p).1 (eq.trans head))
      rw [onRest _ p,onRest _ q] at eq
      exact distinct _ p _ q eq
    rintro ⟨k,⟨inside,distinct⟩,rfl⟩
    refine ⟨k x,inside _ (by simp),_,⟨k,⟨?_,?_⟩,rfl⟩,rfl⟩
    · intro i hi
      have tail := List.mem_cons_of_mem x hi
      exact good.mem_erase_iff.mpr ⟨fun h => fresh ((distinct _ tail _ (by simp) h) ▸ hi),inside _ tail⟩
    exact fun _ hi _ hj => distinct _ (List.mem_cons_of_mem _ hi) _ (List.mem_cons_of_mem _ hj)

theorem palette {s : Word} (hs : same s z13) (k : Key Char) : same (s.map k) (colors k) := by
  constructor
  · intro a ha
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    exact List.mem_eraseDups.mpr (List.mem_map_of_mem (inOld.mpr (hs.1 hc)))
  intro a ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp ha)
  exact List.mem_map_of_mem (hs.2 (inOld.mp hc))

theorem core (k : Key Char) {i : Char} (hi : i ∈ old) : k i ∈ colors k :=
  List.mem_eraseDups.mpr (List.mem_map_of_mem hi)

theorem options : ∀ a ∈ old, ∀ b ∈ old,
    (colors (probe a b)).Nodup ∧ ((colors (probe a b)).length = 7 ∨ (colors (probe a b)).length = 8) :=
  by decide +kernel

end Zodiac.Distance
