import Zodiac.Runs.Support

namespace Zodiac.Runs

open Rotation

inductive Layout
  | narrow
  | wide
  | original
  | later
  deriving DecidableEq, Repr

def fringe : Layout → List Word
  | .narrow => ["C9J|","O","#kf8","?RTG","X6FD","Vj%","HL","P","W"].map String.toList
  | .wide => ["C9J|","Okf8","#?RT","GX6F","DVj%","HLP","W","",""].map String.toList
  | .original => ["C","9","O","J|#k","f8?R","TGX6","FDVj","%HLP","W"].map String.toList
  | .later => ["C","9","Okf","J|#8","?RTG","X6FD","Vj%H","LPW",""].map String.toList

def front (mix : Bool) : List Word :=
  [['A'],['0'],['M'],['N','K','['],if mix then ['E','z'] else ['E'],if mix then [] else ['z']]

def bins (m : Layout) (mix : Bool) := front mix ++ fringe m
def number (m : Layout) (mix : Bool) (s : Char) :=
  (bins m mix).findIdx fun g => g.contains s
def pigment (labels : Word) (i : Nat) := labels.getD i ' '
def tint (m : Layout) (mix : Bool) (labels : Word) : Key Char :=
  fun s => pigment labels (number m mix s)

def closed (g : Word) := g.any fun c => "ANM0C9O".toList.contains c
def holds (g : Word) (d : Nat) := if closed g then g.length = d else g.length ≤ d
def accepts (p : SizeProfile) (groups : List Word) (labels : Word) :=
  ∀ i ∈ List.range groups.length, holds (groups.getD i []) (p (pigment labels i))

def fitting (p : SizeProfile) (groups : List Word) (labels : Word) :=
  labels.Nodup ∧ labels ⊆ Partial.alphabet ∧ labels.length = groups.length ∧ accepts p groups labels

def unseen := "abcdeghi".toList
def supports (g x y : Word) :=
  g.Nodup ∧ (∀ a ∈ g, a ∉ unseen) ∧
  (if closed g then x <:+: copies g 3 ∧ y <:+: copies g 3 else x <:+: g ∧ y <:+: g)

def checked (m : Layout) (mix : Bool) :=
  (bins m mix).length = 15 ∧
  (∀ s ∈ z13 ++ z32, number m mix s < 15) ∧
  (∀ i ∈ List.range 15, supports ((bins m mix).getD i [])
    (project (number m mix) i z13) (project (number m mix) i z32))

instance (g : Word) (d : Nat) : Decidable (holds g d) := by unfold holds; split <;> infer_instance
instance (g x y : Word) : Decidable (supports g x y) := by
  unfold supports
  split <;> infer_instance
instance (m : Layout) (mix : Bool) : Decidable (checked m mix) := by unfold checked; infer_instance
instance (p : SizeProfile) (groups : List Word) (labels : Word) :
    Decidable (accepts p groups labels) := by unfold accepts; infer_instance
instance (p : SizeProfile) (groups : List Word) (labels : Word) :
    Decidable (fitting p groups labels) := by unfold fitting; infer_instance

set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 2048

theorem standard (m : Layout) (mix : Bool) : checked m mix := by
  cases m <;> cases mix <;> decide +kernel

end Zodiac.Runs
