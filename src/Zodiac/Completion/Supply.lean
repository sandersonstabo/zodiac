import Zodiac.Completion.Basic
import Zodiac.Completion.Inventory

namespace Zodiac.Completion

open Rotation Misprint

variable {p : Placement} {g : Key Char}

def spareSign (p : Placement) := if Reserve p then original (17+p.2) else '!'

set_option maxHeartbeats 2000000

set_option synthInstance.maxSize 500 in
theorem inventoryFacts : ∀ p ∈ survivors,
    (Reserve p → spareSign p ∈ observed) ∧
    (∀ i ∈ long, clean p i ∈ observed ∧ clean p i ≠ spareSign p) ∧
    (∀ a ∈ observed, ¬Reserve p → a ∈ z13 ∨ a ∈ long.map (clean p)) := by
  decide +kernel

theorem stockOfStream (ok : possible p) {a l : Char} (seen : a ∈ Stream p g l) : a ∈ observed := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_filter.mp seen).1
  exact ((inventoryFacts _ (survivor ok)).2.1 i hi).1

def CanUse (p : Placement) (g : Key Char) (main spare : Char) :=
  (Stream p g main).Nodup ∧ (Stock p g → Stream p g spare = [] → Reserve p)

theorem canUse (t : Test p g) : CanUse p g 'F' 'M' ∨ CanUse p g 'M' 'F' := by
  by_cases f : Stream p g 'F' = []
  · left
    refine ⟨by simp [f],?_⟩
    intro valid empty
    simpa [Stock,f,empty] using valid
  by_cases m : Stream p g 'M' = []
  · exact .inr ⟨by simp [m],fun _ h => False.elim (f h)⟩
  exact t.either.imp (fun h => ⟨h,fun _ eq => False.elim (m eq)⟩)
    (fun h => ⟨h,fun _ eq => False.elim (f eq)⟩)

end Zodiac.Completion
