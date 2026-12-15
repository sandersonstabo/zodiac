import Zodiac.Misprint.Anchors

namespace Zodiac.Misprint

open Rotation

def omitted (p : Placement) := long.filter (· != eSite p)
def bare (p : Placement) := (omitted p).map original

def coherent (xs : List Mark) := xs.all fun a =>
  xs.all fun b => a.1 != b.1 || a.2 == b.2

def separated (xs : List Mark) (raw : Word) := xs.all fun a => xs.all fun b =>
  a.2 == 'E' || a.2 != b.2 || a.1 == b.1 ||
    decide (¬List.IsInfix [a.1,a.1] (retain [a.1,b.1] raw))

def exclusive (p : Placement) := long.all fun i => decide (exception p i → i = eSite p)

instance (p : Placement) : Decidable (layout p) := by unfold layout; infer_instance
instance (p : Placement) : Decidable (possible p) := by unfold possible; infer_instance

def placements := ((List.range' 1 26).flatMap fun a => (List.range' 1 27).map (fun b => (a,b))).filter (fun p => decide (layout p))

theorem includes {p : Placement} (hp : layout p) : p ∈ placements := by
  have bounds := hp
  unfold layout at bounds
  rw [placements,List.mem_filter,List.mem_flatMap]
  refine ⟨⟨p.1,List.mem_range'.mpr ⟨p.1-1,by omega,by omega⟩,?_⟩,decide_eq_true hp⟩
  exact List.mem_map.mpr ⟨p.2,List.mem_range'.mpr ⟨p.2-1,by omega,by omega⟩,rfl⟩

def condition (p : Placement) :=
  let facts := evidence p
  !coherent facts || (exclusive p && (!separated facts (bare p) || decide (possible p)))

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem certified : placements.all condition = true := by decide +kernel

theorem census : placements.length = 420 ∧
    (placements.filter (fun p => decide (p.1 < p.2))).length = 210 ∧
    (placements.filter fun p => decide (p.1 < p.2) && coherent (evidence p)).length = 23 ∧
    (placements.filter fun p => decide (p.2 < p.1) && coherent (evidence p)).length = 25 ∧
    (placements.filter fun p => decide (p.1 < p.2 ∧ possible p)).length = 2 ∧
    (placements.filter fun p => decide (p.2 < p.1 ∧ possible p)).length = 17 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end Zodiac.Misprint
