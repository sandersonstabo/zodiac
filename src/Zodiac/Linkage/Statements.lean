import Std

namespace Zodiac.Linkage

def total {α : Type} (xs : List α) (f : α → Rat) : Rat := (xs.map f).sum

def marginal {α β : Type} (privateValues : List β) (weight : α → β → Rat) (s : α) :=
  total privateValues (weight s)

def mass {α : Type} (ss : List α) (f : α → Rat) (s : α) := f s / total ss f

def score {α : Type} (ss : List α) (p f g : α → Rat) :=
  total ss fun s => f s * g s / p s

def Factorization : Prop :=
  ∀ {α β γ : Type} (ss : List α) (xs : List β) (ys : List γ)
    (p : α → Rat) (left : α → β → Rat) (right : α → γ → Rat),
    let a := marginal xs left
    let b := marginal ys right
    let joint := total ss fun s => total xs fun x => total ys fun y => left s x * right s y / p s
    score ss p (mass ss a) (mass ss b) = joint / (total ss a * total ss b)

def Baseline : Prop :=
  ∀ {α : Type} (ss : List α) (p f : α → Rat), (∀ s ∈ ss, p s ≠ 0) → total ss f = 1 →
    score ss p p f = 1 ∧ score ss p f p = 1

def WeightedProjection : Prop :=
  ∀ {α : Type} (ys : List α) (proposal reference correction h : α → Rat),
    (∀ y ∈ ys, reference y ≠ 0) → (∀ y ∈ ys, proposal y ≠ 0) →
    let importance := fun y => correction y / (proposal y / reference y)
    (total ys fun y => proposal y * importance y * h y) =
      total ys fun y => reference y * correction y * h y

def RankCutoff : Prop :=
  ∀ {α : Type} (examined rest : List α) (beats : α → Bool) (threshold : Nat),
    threshold ≤ examined.countP beats →
    threshold < 1 + (examined ++ rest).countP beats

end Zodiac.Linkage
