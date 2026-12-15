import Zodiac.Multiplicity.Bound
import Zodiac.Spelling.Unique

namespace Zodiac.Multiplicity

open Rotation Partial Clues Spelling.Example

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

def shape (a b i g : Nat) := z13 ++
    ((z32.drop i).take a ++ (z32.drop (i+a+g)).take b)

def Covers (a b : Nat) := ∀ i ∈ List.range 20, ∀ g ∈ List.range (20-i),
    8538327107784 ≤ lower (shape a b i g)

instance (a b : Nat) : Decidable (Covers a b) := by
  unfold Covers
  infer_instance

theorem longer : Covers 7 6 := by decide +kernel
theorem shorter : Covers 6 7 := by decide +kernel

theorem columns (l w : Word) : (l.zip w).map Prod.fst = l.take w.length := by
  induction l generalizing w with
  | nil => simp
  | cons a l ih => cases w <;> simp [ih]

theorem arrange (a b : Word) (ha : a ⊆ Interior.labels) (hb : b ⊆ Interior.labels)
    (h : Covers a.length b.length) : ∀ p ∈ sites a b,
    values p.mask ⊆ Interior.labels ∧ 8538327107784 ≤ lower (frozen p.mask) := by
  intro p hp
  obtain ⟨i,hi,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hp
  constructor
  · intro c hc
    obtain ⟨s,hs⟩ := value_iff.mp hc
    rcases List.mem_append.mp hs with m | m
    · exact ha (List.of_mem_zip m).2
    exact hb (List.of_mem_zip m).2
  simp only [frozen,signs,Choice.mask,place,List.map_append,columns]
  exact h i hi g hg

theorem positions : ∀ p ∈ trials,
    values p.mask ⊆ Interior.labels ∧ 8538327107784 ≤ lower (frozen p.mask) := by
  intro p hp
  obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨sa,la⟩ := (show ∀ w ∈ turns "RADIANS".toList, w ⊆ Interior.labels ∧ w.length = 7
    by decide +kernel) a ha
  obtain ⟨sb,lb⟩ := (show ∀ w ∈ turns "INCHES".toList, w ⊆ Interior.labels ∧ w.length = 6
    by decide +kernel) b hb
  rcases List.mem_append.mp hp with forward | backward
  · exact arrange a b sa sb (by rw [la,lb]; exact longer) _ forward
  exact arrange b a sb sa (by rw [lb,la]; exact shorter) _ backward

theorem regular : Regular := by
  intro p hp k upper valid agreement
  obtain ⟨named,bound⟩ := positions p hp
  have count := variableBound p.mask named k upper valid agreement
  exact count.strengthen bound (fun _ h => h)

theorem control : Control := by
  obtain ⟨k,good,reading,_,placed⟩ := attainable
  have upper : Upper k z13 := by
    intro i hi
    have present : k i ∈ printed := reading ▸ List.mem_map_of_mem hi
    exact (show printed ⊆ alphabet by decide +kernel) present
  have h := regular target (by decide +kernel) k upper good placed
  rw [reading] at h
  exact h

end Zodiac.Multiplicity
