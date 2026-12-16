import Zodiac.Runs.Choices
import Zodiac.Runs.Witness

namespace Zodiac.Runs

open Rotation

set_option maxRecDepth 8192
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 5000000

theorem realize (f : List Site) (seen : f ∈ families) :
    ∃ k, alphabetic k ∧ Cycling k ∧ hits k = f := by
  rw [← table] at seen
  obtain ⟨s,member,eq⟩ := List.mem_map.mp seen
  obtain ⟨abc,cert⟩ := accepted (sample s member)
  exact ⟨trial s,abc,cert,eq⟩

theorem classification : Classification := by
  exact ⟨by decide +kernel,by decide +kernel,restricted,realize,by decide +kernel,by decide +kernel⟩

theorem overlap {α : Type} {k : Key α} {i j n : Nat} (h : run k i j (n+1))
    (g : run k (i+1) (j+1) (n+1)) : run k i j (n+2) := by
  obtain ⟨a,b,l⟩ := g
  refine ⟨by omega,by omega,?_⟩
  intro r t
  cases r with
  | zero => exact h.2.2 0 (by omega)
  | succ r =>
    rw [Nat.add_comm r,← Nat.add_assoc,← Nat.add_assoc]
    exact l r (by omega)

theorem attained : Attained := by
  refine ⟨?_,?_,?_,?_⟩
  · have all : ∀ s ∈ sites, ∃ f ∈ families, s ∈ f := by decide +kernel
    intro s hs
    obtain ⟨f,hf,mem⟩ := all s hs
    obtain ⟨k,h,valid,rfl⟩ := realize f hf
    exact ⟨k,h,valid,(recorded valid s.1 s.2).mpr mem⟩
  · have all : ∀ s ∈ trios, ∃ f ∈ families, s ∈ f ∧ (s.1+1,s.2+1) ∈ f := by decide +kernel
    intro s hs
    obtain ⟨f,hf,u,v⟩ := all s hs
    obtain ⟨k,h,valid,rfl⟩ := realize f hf
    exact ⟨k,h,valid,overlap ((recorded valid s.1 s.2).mpr u) ((recorded valid _ _).mpr v)⟩
  · obtain ⟨k,h,valid,t⟩ := realize (decode [0,4,7,8]) (by decide +kernel)
    have a : run k 0 7 2 := (recorded valid _ _).mpr (by rw [t]; decide +kernel)
    have b : run k 1 8 2 := (recorded valid _ _).mpr (by rw [t]; decide +kernel)
    have c : run k 2 9 2 := (recorded valid _ _).mpr (by rw [t]; decide +kernel)
    exact ⟨k,h,valid,overlap (overlap a b) (overlap b c)⟩
  · obtain ⟨h,valid⟩ := accepted (sample "ABCDEFGHIJ" (by decide +kernel))
    exact ⟨_,h,valid,first⟩

end Zodiac.Runs
