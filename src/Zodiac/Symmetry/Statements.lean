import Zodiac.Orders.Statements
import Zodiac.Rotation.Groups

namespace Zodiac.Symmetry

open Rotation Orders Counting Multiplicity

inductive View
  | alone
  | joint
  | units
  deriving DecidableEq

def admits : View → Key Char → Prop
  | .alone, k => Upper k z13 ∧ Solo k
  | .joint, k => Shared k
  | .units, k => Panel.Eligible k

def equivalent (v : View) (s t : Word) :=
  ∀ w, Draw s (admits v) w ↔ Draw t (admits v) w

def flip : Char → Char
  | 'z' => 'K'
  | 'K' => 'z'
  | c => c

def Rigidity : Prop :=
  ∀ s t : Word, same s z13 → same t z13 → ∀ v : View,
    equivalent v s t ↔ s = t ∨ v = .alone ∧ s.map flip = t

def edge (a b : Char) : Bool :=
  a != b && (a == '0' || b == '0' ||
    (a == 'N' && (b == 'A' || b == 'E')) || (b == 'N' && (a == 'A' || a == 'E')) ||
    (a == 'M' && (b == 'E' || b == 'z' || b == 'K')) ||
    (b == 'M' && (a == 'E' || a == 'z' || a == 'K')))

def witnesses (v : View) (a b : Char) := ∃ k, admits v k ∧ k a = k b

def Edges : Prop :=
  ∀ v : View, ∀ a ∈ old, ∀ b ∈ old, witnesses v a b ↔ edge a b = false

def adjacency (a : Char) := old.filter (edge a)
def degree (a : Char) := (adjacency a).length
def profile (a : Char) := (degree a,(adjacency a).any fun b => degree b == 4)

def Fingerprint : Prop :=
  ∀ a ∈ old, ∀ b ∈ old, profile a = profile b ↔ a = b ∨ flip a = b

end Zodiac.Symmetry
