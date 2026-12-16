import Zodiac.Ends.Grouping

namespace Zodiac.Ends

open Rotation Counting

def doubles := ['A','M','N']
def doublesHidden := paint doubles 'A' z13
def otherThree := ['E','z','K']

theorem layer {x s : Word} {c : Char} {f : Rule} {m n : Nat}
    (hc : c ∈ s) (h : similar f x s c)
    (model : waysFor f 0 (paint s c x) (paint s c x).length = m)
    (parts : waysFor (fun _ _ => true) 0 (color s x) (color s x).length = n) :
    Size (options f x) (m*n) := by
  have outer := countWays f 0 (paint s c x) _ rfl
  have inner := uncolored (color s x)
  rw [model] at outer
  rw [parts] at inner
  exact groupColors hc h outer inner

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem doublesWays : Size (fun w => List.Perm w (color doubles z13)) 90 := by
  have count : waysFor (fun _ _ => true) 0 (color doubles z13) (color doubles z13).length = 90 :=
    by decide +kernel
  rw [←count]
  exact uncolored _

theorem collapse (f : Rule) (n : Nat) (h : similar f z13 doubles 'A')
    (k : Size (options f doublesHidden) n) :
    waysFor f 0 z13 13 = n*90 :=
  (countWays f 0 z13 13 rfl).unique (groupColors (by decide +kernel) h k doublesWays)

theorem strictPositions : waysFor frequencyAt 0 z13 13 = 2160 := by
  apply collapse frequencyAt 24 (by unfold similar; decide +kernel)
  exact layer (s := singles) (c := 'E') (m := 1) (n := 24) (by decide +kernel)
    (by unfold similar; decide +kernel) (by decide +kernel) (by decide +kernel)

theorem singlePositions : waysFor (positionsOf singles) 0 z13 13 = 32400 := by
  apply collapse (positionsOf singles) 360 (by unfold similar; decide +kernel)
  exact layer (s := singles) (c := 'E') (m := 15) (n := 24) (by decide +kernel)
    (by unfold similar; decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lightPositions : waysFor (positionsOf light) 0 z13 13 = 75600 := by
  apply collapse (positionsOf light) 840 (by unfold similar; decide +kernel)
  exact layer (s := light) (c := 'z') (m := 140) (n := 6) (by decide +kernel)
    (by unfold similar; decide +kernel) (by decide +kernel) (by decide +kernel)

theorem hookPositions : waysFor (positionsOf ['[']) 0 z13 13 = 272160 := by
  apply collapse (positionsOf ['[']) 3024 (by unfold similar; decide +kernel)
  exact layer (s := otherThree) (c := 'E') (m := 504) (n := 6) (by decide +kernel)
    (by unfold similar; decide +kernel) (by decide +kernel) (by decide +kernel)

theorem maskSizes : MaskSizes := by
  have h := (formatSize ['[']).transport
    (Q := historical) (fun _ => and_congr_right fun _ => and_comm)
  have l := formatSize light
  have e := formatSize singles
  have p := frequencySize
  rw [hookPositions] at h
  rw [lightPositions] at l
  rw [singlePositions] at e
  rw [strictPositions] at p
  exact ⟨h,l,e,p⟩

end Zodiac.Ends
