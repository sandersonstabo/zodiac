import Std

namespace Zodiac.Components

variable {α : Type}

def Batch (k : Nat) (accept : α → Prop) :=
  ∃ w : Fin k → α, (∀ i j, w i = w j → i = j) ∧ ∀ i, accept (w i)

def Retains (k : Nat) (cost : α → Nat) (source kept : α → Prop) :=
  (∀ x, kept x → source x) ∧ ∀ x, source x →
    kept x ∨ Batch k (fun y => kept y ∧ cost y ≤ cost x)

def Compose : Prop :=
  ∀ {α : Type} {k : Nat} {cost : α → Nat} {a b c : α → Prop},
    Retains k cost a b → Retains k cost b c → Retains k cost a c

def Combine : Prop :=
  ∀ {α β : Type} {k : Nat} {f : α → Nat} {g : β → Nat}
    {a a' : α → Prop} {b b' : β → Prop},
    Retains k f a a' → Retains k g b b' →
    Retains k (fun p : α × β => f p.1 + g p.2)
      (fun p => a p.1 ∧ b p.2) (fun p => a' p.1 ∧ b' p.2)

def Union : Prop :=
  ∀ {α ι : Type} {k : Nat} {f : α → Nat} {a a' : ι → α → Prop},
    (∀ i, Retains k f (a i) (a' i)) →
    Retains k f (fun x => ∃ i, a i x) (fun x => ∃ i, a' i x)

def Threshold : Prop :=
  ∀ {α : Type} {k : Nat} {cost : α → Nat} {a b : α → Prop} (n : Nat),
    Retains k cost a b →
    (Batch k (fun x => a x ∧ cost x < n) ↔ Batch k (fun x => b x ∧ cost x < n))

def ExactBelow : Prop :=
  ∀ {α : Type} {k : Nat} {cost : α → Nat} {a b : α → Prop} (n : Nat),
    Retains k cost a b → ¬Batch k (fun x => b x ∧ cost x < n) →
    ∀ x, cost x < n → (a x ↔ b x)

def CombineFlags : Prop :=
  ∀ {α β : Type} {k : Nat} {f : α → Nat} {g : β → Nat}
    {a a' : α → Prop} {b b' : β → Prop}
    (left : α → Bool) (right : β → Bool) (want : Bool → Prop),
    (∀ q, Retains k f (fun x => a x ∧ left x = q) (fun x => a' x ∧ left x = q)) →
    (∀ q, Retains k g (fun x => b x ∧ right x = q) (fun x => b' x ∧ right x = q)) →
    Retains k (fun p : α × β => f p.1 + g p.2)
      (fun p => a p.1 ∧ b p.2 ∧ want (left p.1 || right p.2))
      (fun p => a' p.1 ∧ b' p.2 ∧ want (left p.1 || right p.2))

def mosaic {σ : Type} (side : σ → Bool) (x y : σ → α) (j : σ) :=
  if side j then x j else y j

def Additive : Prop :=
  ∀ {α ι σ : Type} (terms : List ι) (scope : ι → List σ) (side : σ → Bool)
    (owner : ι → Bool) (cost : ι → (σ → α) → Nat) (x y : σ → α),
    (∀ t ∈ terms, ∀ a b, (∀ i ∈ scope t, a i = b i) → cost t a = cost t b) →
    (∀ t ∈ terms, ∀ i ∈ scope t, side i = owner t) →
    (terms.map fun t => cost t (mosaic side x y)).sum =
      ((terms.filter owner).map fun t => cost t x).sum +
      ((terms.filter fun t => !(owner t)).map fun t => cost t y).sum

def Prune : Prop :=
  ∀ {α : Type} {k : Nat} {cost lower : α → Nat} {a kept : α → Prop},
    (∀ x, kept x → a x) → (∀ x, a x → lower x ≤ cost x) →
    (∀ x, a x → ¬kept x → Batch k (fun z => kept z ∧ cost z ≤ lower x)) →
    Retains k cost a kept

end Zodiac.Components
