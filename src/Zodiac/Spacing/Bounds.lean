import Zodiac.Spacing.Statements

namespace Zodiac.Spacing

structure Bound where
  literal : Nat
  errors : Nat
  joint : Nat
  deriving Repr, DecidableEq

def covers (k : Nat) (b : Bound) (c : Counts) :=
  c.exactWays ≤ b.literal ∧ c.oneWay ≤ b.errors ∧ score k c ≤ b.joint

def tight (k : Nat) (c : Counts) : Bound := ⟨c.exactWays,c.oneWay,score k c⟩

def unite (x y : Bound) : Bound :=
  ⟨x.literal+y.literal, x.errors+y.errors, x.joint+y.joint⟩

def best (x y : Bound) : Bound :=
  ⟨max x.literal y.literal, max x.errors y.errors, max x.joint y.joint⟩

def chain (x y : Bound) : Bound :=
  ⟨x.literal*y.literal, x.errors*y.literal + x.literal*y.errors,
   min (x.joint*y.literal + x.literal*y.errors) (x.errors*y.literal + x.literal*y.joint)⟩

structure Split where
  chosen : Counts
  other : Bound
  deriving Repr, DecidableEq

def rightOf (k : Nat) (x y : Split) : Split :=
  ⟨append x.chosen y.chosen,
   best (chain (tight k x.chosen) y.other)
     (chain x.other (best (tight k y.chosen) y.other))⟩

def combine (x y : Split) : Split :=
  ⟨add x.chosen y.chosen, unite x.other y.other⟩

def accounts {α : Type} (k : Nat) (f : α → Counts) (x : α) (s : Split) :=
  f x = s.chosen ∧ ∀ y, y ≠ x → covers k s.other (f y)

def Suffix : Prop :=
  ∀ {α β γ : Type} (k : Nat) (f : α → Counts) (g : β → Counts)
    (left : γ → α) (right : γ → β) (x : γ) (s t : Split),
    (∀ y, left y = left x → right y = right x → y = x) →
    accounts k f (left x) s → accounts k g (right x) t →
    accounts k (fun y => append (f (left y)) (g (right y))) x (rightOf k s t)

def SumBound : Prop :=
  ∀ {α : Type} (k : Nat) (x : α) (segments : List ((α → Counts) × Split)),
    (∀ t ∈ segments, accounts k t.1 x t.2) →
    accounts k (fun y => (segments.map fun t => t.1 y).foldr add ⟨0,0⟩) x
      ((segments.map Prod.snd).foldr combine ⟨⟨0,0⟩,⟨0,0,0⟩⟩)

def Certified : Prop :=
  ∀ {α : Type} (k : Nat) (f : α → Counts) (x : α) (s : Split), accounts k f x s →
    (s.other.joint < score k s.chosen → ∀ y, y ≠ x → score k (f y) < score k (f x)) ∧
    (s.other.literal < s.chosen.exactWays → ∀ y, y ≠ x → (f y).exactWays < (f x).exactWays)

end Zodiac.Spacing
