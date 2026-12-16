import Zodiac.Controls.Statements

namespace Zodiac.Controls

open Rotation Runs Window

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

theorem forced (one : cyclesOf k v (small pad)) (two : cyclesOf k v (large pad))
    (l : k c ∈ Partial.alphabet) (h : 1 < v.count c) : k c ∈ Local.domain := by
  have r : ¬ (project k (k c) v).Nodup := by
    intro nd
    have bad := List.nodup_iff_count.mp nd c
    rw [project,List.count_filter (by simp)] at bad
    omega
  obtain ⟨u,nu,e,hu⟩ := one (k c)
  obtain ⟨w,nw,f,hw⟩ := two (k c)
  obtain ⟨pos,su⟩ := closedWheel nu hu r
  obtain ⟨_,sw⟩ := closedWheel nw hw r
  have a := nu.length_le_of_subset (fun _ g => mem_fragment hw (su g))
  have b := nw.length_le_of_subset (fun _ g => mem_fragment hu (sw g))
  have d : small pad (k c) = large pad (k c) := by omega
  have test : ∀ x ∈ Partial.alphabet, small pad x = large pad x → x ∈ Local.domain := by
    cases pad <;> decide +kernel
  exact test _ l d

end Zodiac.Controls
