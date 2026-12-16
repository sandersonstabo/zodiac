import Zodiac.Emission.Schedule

namespace Zodiac.Emission.Capacity

structure Event where
  law : Nat → Nat
  scale : Nat

abbrev Prior := Nat → Nat

def total (sizes : List Nat) (p : Prior) := (sizes.map p).sum

def update (p : Prior) (e : Event) (m : Nat) := p m * e.law m

def observed (p : Prior) (events : List Event) (m : Nat) :=
  p m * (events.map fun e => e.law m).prod

def conditional (sizes : List Nat) (p : Prior) (e : Event) : Fraction :=
  (total sizes (update p e), total sizes p * e.scale)

def sample (sizes : List Nat) (p : Prior) : List Event → Fraction
  | [] => (1,1)
  | e::es => combine (conditional sizes p e) (sample sizes (update p e) es)

def integrated (sizes : List Nat) (p : Prior) (events : List Event) : Fraction :=
  (total sizes (observed p events), total sizes p * (events.map Event.scale).prod)

def Admissible (sizes : List Nat) (p : Prior) (events : List Event) :=
  (∀ e ∈ events, 0 < e.scale) ∧
  ∃ m ∈ sizes, 0 < p m ∧ ∀ e ∈ events, 0 < e.law m

def Marginalization : Prop :=
  ∀ (sizes : List Nat) (p : Prior) (es : List Event),
    Admissible sizes p es →
    Defined (sample sizes p es) ∧ Defined (integrated sizes p es) ∧
    EqualValue (sample sizes p es) (integrated sizes p es)

def UpdateRule : Prop :=
  ∀ (sizes : List Nat) (p : Prior) (es : List Event) (e : Event),
    Admissible sizes p (es ++ [e]) →
    Defined (conditional sizes (observed p es) e) ∧
    EqualValue (conditional sizes (observed p es) e)
      (increment (integrated sizes p es) (integrated sizes p (es ++ [e])))

def ShortInvariant : Prop :=
  ∀ (sizes : List Nat) (p : Prior) (unit : Event) (es : List Event),
    (∀ m, unit.law m = unit.scale) →
    EqualValue (integrated sizes p (unit::es)) (integrated sizes p es)

end Zodiac.Emission.Capacity
