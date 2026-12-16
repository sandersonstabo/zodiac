import Std

namespace Zodiac.Truncation

variable {α : Type}

structure Component (α : Type) where
  weight : Nat
  mass : α → Nat
  seen : List α
  limit : Nat

def listed (cs : List (Component α)) (x : α) := ∃ c ∈ cs, x ∈ c.seen

def certified (eligible : α → Prop) (cs : List (Component α)) :=
  ∀ c ∈ cs, ∀ x, eligible x → x ∉ c.seen → c.mass x ≤ c.limit

def mixture (cs : List (Component α)) (x : α) :=
  (cs.map fun c => c.weight * c.mass x).sum

def limit (cs : List (Component α)) :=
  (cs.map fun c => c.weight * c.limit).sum

def ranked (eligible : α → Prop) (cs : List (Component α)) (xs : List α) :=
  xs.Nodup ∧ xs.Pairwise (fun a b => mixture cs b ≤ mixture cs a) ∧
  (∀ x ∈ xs, eligible x) ∧
  ∀ a ∈ xs, ∀ b, eligible b → b ∉ xs → mixture cs b ≤ mixture cs a

def ListCutoff : Prop :=
  ∀ (A : Type) (eligible : A → Prop) (cs : List (Component A)) (xs : List A),
  certified eligible cs →
  ranked (fun x => eligible x ∧ listed cs x) cs xs →
  (∀ x ∈ xs, limit cs < mixture cs x) →
  ranked eligible cs xs ∧
  ∀ x ∈ xs, ∀ y, eligible y → mixture cs x ≤ mixture cs y → listed cs y

def totalWeight (cs : List (Component α)) := (cs.map Component.weight).sum

def Approximation : Prop :=
  ∀ (A : Type) (cs : List (Component A)) (m : Component A → A → Nat) (k : Nat)
    (x : A), (∀ c ∈ cs, c.mass x ≤ m c x + k ∧ m c x ≤ c.mass x + k) →
  let s := (cs.map fun c => c.weight * m c x).sum
  mixture cs x ≤ s + totalWeight cs * k ∧ s ≤ mixture cs x + totalWeight cs * k

abbrev Symbol (V A : Type) := Sum V A

structure Factor (V A : Type) where
  pattern : List (Symbol V A)
  multiplier : Nat
  score : List A → Int

variable {V A : Type}

def observe (k : V → A) (s : Symbol V A) := Sum.elim k id s

def choices (alphabet : List A) (p : V → Option A) (s : Symbol V A) :=
  match Sum.elim p some s with
  | none => alphabet
  | some a => [a]

def completions (alphabet : List A) (p : V → Option A) : List (Symbol V A) → List (List A)
  | [] => [[]]
  | a :: w => (choices alphabet p a).flatMap fun x =>
      (completions alphabet p w).map (List.cons x)

def covers (alphabet : List A) (p : V → Option A) (k : V → A) :=
  (∀ v, k v ∈ alphabet) ∧ ∀ v b, p v = some b → k v = b

def high (alphabet : List A) (p : V → Option A) (f : Factor V A) :=
  (((completions alphabet p f.pattern).map f.score).max?).getD 0

def upper (alphabet : List A) (p : V → Option A) (fs : List (Factor V A)) :=
  (fs.map fun f => (f.multiplier : Int) * high alphabet p f).sum

def score (k : V → A) (fs : List (Factor V A)) :=
  (fs.map fun f => (f.multiplier : Int) * f.score (f.pattern.map (observe k))).sum

def BranchBound : Prop :=
  ∀ (V A : Type) (alphabet : List A) (p : V → Option A) (fs : List (Factor V A))
    (k : V → A), covers alphabet p k → score k fs ≤ upper alphabet p fs ∧
    ∀ t, upper alphabet p fs < t → score k fs < t

def ExactBound : Prop :=
  ∀ (V A : Type) (alphabet : List A) (k : V → A) (fs : List (Factor V A)),
    upper alphabet (fun v => some (k v)) fs = score k fs

end Zodiac.Truncation
