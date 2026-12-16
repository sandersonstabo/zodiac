import Zodiac.Alternatives.Ledger

namespace Zodiac.Alternatives

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

set_option Elab.async false

theorem optionTables : options angle = lefts ledger ∧ options distance = rights ledger := by
  unfold options lefts rights
  rw [← listNames,List.flatMap_map,List.flatMap_map]
  simp only [List.flatMap_def]
  constructor
  · apply congrArg List.flatten
    apply List.map_congr_left
    intro e mem
    rw [(full e mem).1]
  · apply congrArg List.flatten
    apply List.map_congr_left
    intro e mem
    rw [(full e mem).2]

def bounded (v : List Entry) :=
  ∀ m ∈ finalRows (lefts v) (rights ledger), m ∈ close ++ further

instance (v : List Entry) : Decidable (bounded v) := by
  unfold bounded
  infer_instance

theorem join {u v : List Entry} (a : bounded u) (b : bounded v) : bounded (u ++ v) := by
  unfold bounded finalRows lefts at *
  rw [List.flatMap_append,List.flatMap_append,List.forall_mem_append]
  exact ⟨a,b⟩

theorem limited0 : bounded stage0 := by decide +kernel
theorem limited1 : bounded stage1 := by decide +kernel
theorem limited2 : bounded stage2 := by decide +kernel
theorem limited3 : bounded stage3 := by decide +kernel
theorem limited4 : bounded stage4 := by decide +kernel
theorem limited5 : bounded stage5 := by decide +kernel
theorem limited6 : bounded stage6 := by decide +kernel
theorem limited7 : bounded stage7 := by decide +kernel
theorem limited8 : bounded stage8 := by decide +kernel
theorem limited9 : bounded stage9 := by decide +kernel

theorem finalists : ∀ m ∈ finalRows (options angle) (options distance), m ∈ close ++ further := by
  rw [optionTables.1,optionTables.2]
  change bounded ledger
  exact (join limited0 (join limited1 (join limited2 (join limited3 (join limited4 (join limited5 (join limited6 (join limited7 (join limited8 limited9)))))))))

end Zodiac.Alternatives
