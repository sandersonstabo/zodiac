import Zodiac.Inverse.Cells

namespace Zodiac.Inverse

open Rotation Runs Counting Window

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {a : Char} {i j n : Nat}

theorem compressed (k : Key Char) (a : Char) :
    (project k a distinctSigns).length = (distinctSigns.map k).count a := by
  have h := rankCount k a distinctSigns distinctSigns.length
  rw [← List.map_take] at h
  simpa [rank] using h

theorem content (k : Key Char) (a c : Char) :
    c ∈ project k a distinctSigns ↔ c ∈ project k a z13.eraseDups ∨ c ∈ project k a z32 := by
  have eq : c ∈ distinctSigns ↔ c ∈ z13 ∨ c ∈ z32 := by
    have one : distinctSigns ⊆ z13 ++ z32 := by decide +kernel
    have two : z13 ++ z32 ⊆ distinctSigns := by decide +kernel
    rw [← List.mem_append]
    exact ⟨fun h => one h,fun h => two h⟩
  simp only [project,List.mem_filter,List.mem_eraseDups,eq,or_and_right]

theorem within (k : Key Char) (a : Char) :
    ∀ c ∈ project k a distinctSigns, c ∉ unseen := by
  have check : ∀ c ∈ distinctSigns, c ∉ unseen := by decide +kernel
  intro c hc
  exact check c (List.mem_filter.mp hc).1

theorem feasibleIff (s : simple k) (a : Char) (h : n ≤ 7) :
    feasible k a n ↔ (distinctSigns.map k).count a ≤ n ∧ steps (project k a z32) n := by
  rw [← compressed]
  apply gapTheorem _ _ _ n (tiny s _) (tripleFree _ sparseLong k a) (by exact Nat.le_trans h (by decide))
    _ (content k a) (within k a)
  exact List.filter_sublist.nodup (by decide +kernel : distinctSigns.Nodup)

theorem fitsIff (s : simple k) (h : ∀ a, p a ≤ 7) :
    fits k p ↔ cycles p (z32.map k) ∧ ∀ a, (distinctSigns.map k).count a ≤ p a := by
  rw [← cycleIff]
  constructor
  · intro f
    exact ⟨fun a => ((feasibleIff s a (h a)).mp (f a)).2,fun a => ((feasibleIff s a (h a)).mp (f a)).1⟩
  rintro ⟨c,b⟩ a
  exact (feasibleIff s a (h a)).mpr ⟨b a,c a⟩

theorem fitsBoth (s : simple k) (pad : Bool) : fits k (small pad) ∧ fits k (large pad) ↔
    cycles (small pad) (z32.map k) ∧ cycles (large pad) (z32.map k) ∧
    ∀ a, (distinctSigns.map k).count a ≤ sharedSize pad a := by
  rw [fitsIff s (monotone (pad := pad)).1.2,fitsIff s (monotone (pad := pad)).2.1.2]
  simp only [sharedSize,Nat.le_min,forall_and]
  grind

end Zodiac.Inverse
