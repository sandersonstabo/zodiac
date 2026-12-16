import Zodiac.Ends.Hidden

namespace Zodiac.Ends

open Rotation Marginal Counting Profiles Intervals

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem fixedPositions : FixedPositions := by
  unfold FixedPositions
  decide +kernel

theorem denominator : Size admissible 27300 := by
  have a : Size panel 455 := ⟨panels,panelsNd,by decide +kernel,fun _ => panelMem⟩
  have b : Size (selection capitals 3) 60 :=
    selectionCount ['a','b','c'] capitals (by decide +kernel) (by decide +kernel)
  exact a.prod b

def zone := panels.filter narrow
def compact := cartesian zone (Ordering.arrangements 3 capitals)
def spacedList := compact.filter spaced
def firstList := spacedList.filter fullOrder
def lastList := spacedList.filter shortOrder

theorem compactND : compact.Nodup :=
  cartesianNd (panelsNd.filter narrow) (ndOrders capitals (by decide +kernel) _)

theorem compactIff (p : Layout) : p ∈ compact ↔ admissible p ∧ narrow p.1 := by
  rw [compact,cartesianMem,zone,List.mem_filter,panelMem,
    Ordering.listed _ _ (by decide +kernel),admissible]
  exact and_right_comm

theorem spacedIff (p : Layout) : p ∈ spacedList ↔ admissible p ∧ narrow p.1 ∧ spaced p := by
  rw [spacedList,List.mem_filter,compactIff,and_assoc]

theorem fiveEq (p : Layout) : admissible p ∧ narrow p.1 ∧ spaced p ∧ shortOrder p ↔ p ∈ five := by
  have eq : five.Perm lastList := by decide +kernel
  rw [eq.mem_iff,lastList,List.mem_filter,spacedIff,and_assoc,and_assoc]

theorem blank : Blank := by
  have nd : spacedList.Nodup := compactND.filter _
  refine ⟨denominator,⟨compact,compactND,by decide +kernel,compactIff⟩,
    ⟨spacedList,nd,by decide +kernel,spacedIff⟩,
    ⟨firstList,nd.filter fullOrder,by decide +kernel,?_⟩,
    by decide +kernel,rfl,fiveEq,by decide +kernel⟩
  intro p
  rw [firstList,List.mem_filter,spacedIff,and_assoc,and_assoc]

end Zodiac.Ends
