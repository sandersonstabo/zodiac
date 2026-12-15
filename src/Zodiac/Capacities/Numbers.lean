import Zodiac.Capacities.Binding

namespace Zodiac.Capacities

open Rotation Inventory Counting

set_option maxRecDepth 16384
set_option maxHeartbeats 15000000

def sizes : List (Nat × Nat) :=
  [(4,5),(1,2),(1,1),(2,3),(7,6),(2,1),(1,1),(2,1),(4,5),(0,0),(1,0),(3,3),(1,1),
   (4,5),(4,4),(1,2),(0,0),(3,5),(4,4),(4,6),(1,3),(1,1),(1,2),(1,0),(1,2),(0,0)]

def capacities (a : Letter) := (early a,late a)

theorem supplied : (List.finRange 26).map capacities = sizes := by decide +kernel

abbrev Demand := Bool × Nat

def request (g : Word) : Demand := (closed g,g.length)

def permits (d : Demand) (k : Nat) := if d.1 then d.2 == k else decide (d.2 ≤ k)

def breadth (q : Profile) (d : Demand) :=
  match q with
  | .free => 26
  | .excluding letters =>
    ((List.finRange 26).filter fun a => !d.1 || !(letters.contains (letter a))).length
  | .early => (sizes.filter fun (s : Nat × Nat) => permits d s.1).length
  | .late => (sizes.filter fun (s : Nat × Nat) => permits d s.2).length
  | .both => (sizes.filter fun (s : Nat × Nat) => permits d s.1 && permits d s.2).length

def takeAway (q : Profile) (d e : Demand) :=
  uniformRemoval q || (if d.1 then d.2 == e.2 else decide (d.2 ≤ e.2))

def volume (q : Profile) : List Demand → Nat
  | [] => 1
  | d :: rest => volume q rest * (breadth q d - rest.countP (takeAway q d))

theorem sizeAt (q : Profile) (g : Word) :
    (domain q g).length = breadth q (request g) := by
  cases q with
  | free => change ((List.finRange 26).filter fun _ => true).length = 26; decide +kernel
  | excluding _ => rfl
  | early | late | both =>
    simp only [breadth]
    rw [← supplied,List.filter_map,List.length_map]
    rfl

theorem equivalent (q : Profile) (p : Pattern) :
    value q p = volume q (p.map request) := by
  induction p with
  | nil => rfl
  | cons g p ih =>
    rw [value,List.map_cons,volume,ih,sizeAt,List.countP_map]
    rfl

def scheme (p : Pattern) := (arrange p).map request

def number (link : Bool) (q : Profile) :=
  (((patterns link).map scheme).map (volume q)).sum

theorem computed (link : Bool) (q : Profile) : Size (Admits link q) (number link q) := by
  have h : total link q = number link q := by
    rw [total,number,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    exact equivalent q _
  rw [← h]
  exact countReadings _ _

def profiles := [Profile.free,.early,.late,.both]

end Zodiac.Capacities
