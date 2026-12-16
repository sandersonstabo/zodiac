import Zodiac.Diagonal.Geometry
import Zodiac.Intervals.Panel

namespace Zodiac.Diagonal

open Intervals Profiles Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000

theorem amount (f : Cells → Bool) (n : Nat) (eq : (panels.filter f).length = n) : count f n := by
  refine ⟨panels.filter f,panelsNd.filter f,eq,?_⟩
  intro s
  rw [List.mem_filter,panelMem]

theorem sizes : Size panel 455 ∧ count one 4 ∧ count split 135 ∧
    count (fun s => split s && one s) 2 ∧ count compact 4 ∧ count (fun s => compact s && one s) 2 :=
  ⟨⟨panels,panelsNd,by decide +kernel,fun _ => panelMem⟩,amount _ _ (by decide +kernel),
   amount _ _ (by decide +kernel),amount _ _ (by decide +kernel),amount _ _ (by decide +kernel),
   amount _ _ (by decide +kernel)⟩

theorem projection : count allNine 8 := amount _ _ (by decide +kernel)

theorem combined : count either 19 := amount _ _ (by decide +kernel)

theorem cluster : Cluster := by
  obtain ⟨a,b,c⟩ := sizes
  exact ⟨a,b,projection,combined,c⟩

end Zodiac.Diagonal
