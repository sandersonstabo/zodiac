import Std

namespace Zodiac.Marginal

abbrev Distribution (α : Type) := List (α × Nat)
abbrev Transition (α : Type) := α → Distribution α

variable {α : Type}

def moment (p : Distribution α) (w : α → Nat) :=
  (p.map (fun (s, m) => m * w s)).sum

def add [DecidableEq α] (x : α) (m : Nat) : Distribution α → Distribution α
  | [] => [(x,m)]
  | (y,n) :: p => if x = y then (y,m+n) :: p else (y,n) :: add x m p

def collect [DecidableEq α] : Distribution α → Distribution α
  | [] => []
  | (x,m) :: p => add x m (collect p)

def extendStates (p : Distribution α) (t : Transition α) :=
  p.flatMap fun (x,m) => (t x).map fun (y,n) => (y,m*n)

def forward [DecidableEq α] (p : Distribution α) : List (Transition α) → Distribution α
  | [] => p
  | t :: ts => forward (collect (extendStates p t)) ts

def paths (w : α → Nat) : List (Transition α) → α → Nat
  | [] => w
  | t :: ts => fun s => moment (t s) (paths w ts)

def StateReduction : Prop :=
  ∀ {α : Type} [DecidableEq α] (p : Distribution α) (ts : List (Transition α)) (w : α → Nat),
    moment (forward p ts) w = moment p (paths w ts)

def Raises (afterTotal afterWeight beforeTotal beforeWeight : Nat) : Prop :=
  afterWeight * beforeTotal > beforeWeight * afterTotal

def Reweighted (p : Distribution α) (w : α → Nat) :=
  p.map (fun (s, m) => (s,m * w s))

def Evidence : Prop :=
  ∀ {α : Type} (p : Distribution α) (signs matchScore : α → Nat),
    Raises (moment p signs) (moment (Reweighted p signs) matchScore) (moment p (fun _ => 1)) (moment p matchScore)
    ↔ Raises (moment p matchScore) (moment (Reweighted p matchScore) signs) (moment p (fun _ => 1)) (moment p signs)

end Zodiac.Marginal
