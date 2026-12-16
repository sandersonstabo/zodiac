import Zodiac.Marginal.Windows

namespace Zodiac.Marginal

open Rotation Counting

theorem spacing : Spacing := by
  unfold Spacing
  decide +kernel

theorem coverage : Coverage := by
  intro letters nodup count
  have a := grid (A := fun _ => letters) (s := z13.eraseDups) (by decide +kernel) (fun _ _ => nodup)
  have sz : (z13.eraseDups.map fun _ => letters.length).prod = 208827064576 := by
    simp only [count]
    decide +kernel
  rw [sz] at a
  have h : Orders.same z13.eraseDups z13 :=
    ⟨fun _ => List.mem_eraseDups.mp,fun _ => List.mem_eraseDups.mpr⟩
  apply (Orders.transport h _ _ a).transport
  intro t
  simp only [Draw,Grid,List.mem_eraseDups]

end Zodiac.Marginal
