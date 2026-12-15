import Std

namespace Zodiac.Spacing

abbrev Letter := Fin 26
abbrev Site := Letter × Option Letter

structure Counts where
  exactWays : Nat
  oneWay : Nat
  deriving Repr, DecidableEq

def add (a b : Counts) : Counts :=
  ⟨a.exactWays + b.exactWays, a.oneWay + b.oneWay⟩

def append (a b : Counts) : Counts :=
  ⟨a.exactWays * b.exactWays, a.exactWays * b.oneWay + a.oneWay * b.exactWays⟩

def score (k : Nat) (c : Counts) := k * c.exactWays + c.oneWay

def agrees (s : Site) := s.2 = none ∨ s.2 = some s.1

instance (s : Site) : Decidable (agrees s) := by unfold agrees; infer_instance

def substitutions (s : Site) := ((List.finRange 26).filter fun x =>
  decide (x ≠ s.1 ∧ agrees (x,s.2))).length

def earlier : List Site → Nat
  | [] => 1
  | t::ts => (if agrees t then 1 else 0) * earlier ts

def changed : List Site → Nat
  | [] => 0
  | t::ts => substitutions t * earlier ts + (if agrees t then 1 else 0) * changed ts

def countSites (ts : List Site) : Counts := ⟨earlier ts, changed ts⟩

def gaps (ts : List Site) := (ts.filter fun s => s.2.isNone).length
def differences (ts : List Site) := (ts.filter fun s => decide (¬agrees s)).length

def Emission : Prop :=
  ∀ ts : List Site,
    countSites ts = ⟨if differences ts = 0 then 1 else 0,
      if differences ts = 0 then 25 * gaps ts else if differences ts = 1 then 1 else 0⟩

def Join : Prop :=
  ∀ left right : List Site, countSites (left ++ right) = append (countSites left) (countSites right)

def Hidden : Prop :=
  ∀ ts : List Site, gaps ts = ts.length →
    score (25 * ts.length) (countSites ts) = 50 * ts.length

def Marginal : Prop :=
  ∀ (k hidden : Nat) (eligible : List Counts),
    let withErrors := fun c : Counts => Counts.mk c.exactWays (c.oneWay + 25 * hidden * c.exactWays)
    let sum := fun cs : List Counts => cs.foldr add ⟨0,0⟩
    score k (sum (eligible.map withErrors)) = score (k + 25 * hidden) (sum eligible)

end Zodiac.Spacing
