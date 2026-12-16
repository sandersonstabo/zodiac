import Zodiac.Catalog.Statements

namespace Zodiac.Regions

abbrev Group (ι : Type) := ι → Bool
abbrev Legal (ι : Type) := Group ι → Bool

variable {ι α : Type}

def within (a b : Group ι) := ∀ i, a i → b i

def box (lo hi x : Group ι) := within lo x ∧ within x hi

def downward (f : Legal ι) := ∀ a b, within a b → f b → f a

def force [DecidableEq ι] (a : Group ι) (i : ι) : Group ι := fun j => i == j || a j

def ban [DecidableEq ι] (b : Group ι) (i : ι) : Group ι := fun j => i != j && b j

def narrow [DecidableEq ι] (f : Legal ι) (a b : Group ι) : Group ι :=
  fun i => b i && f (force a i)

abbrev Interval (ι : Type) := Group ι × Group ι

inductive Carve [DecidableEq ι] (f : Legal ι) :
    Group ι → Group ι → List (Interval ι) → Prop
  | reject {a b} (h : f a = false) : Carve f a b []
  | accept {a b} (h : f b = true) : Carve f a b [(a,b)]
  | prune {a b result} (h : Carve f a (narrow f a b) result) : Carve f a b result
  | split {a b i u v} (l : Carve f (force a i) b u) (r : Carve f a (ban b i) v) :
      Carve f a b (u ++ v)

def contains (x : Group ι) (p : Interval ι) := box p.1 p.2 x

open scoped Classical

def Correct : Prop :=
  ∀ {ι : Type} [DecidableEq ι] (f : Legal ι), downward f →
    ∀ a b result, Carve f a b result → ∀ x,
      (result.filter (fun p => decide (contains x p))).length =
        if box a b x ∧ f x then 1 else 0

def Conflict : Prop :=
  ∀ {ι : Type} (f : Legal ι) (a b : Group ι),
    f a → ¬f b → within a b → ∃ i, b i ∧ ¬a i

def merged (a b : ι → α → Bool) : ι → α → Bool := fun i v => a i v || b i v

def holds (a : ι → α → Bool) (x : ι → α) := ∀ i, a i (x i) = true

def Combination : Prop :=
  ∀ {ι α : Type} (a b : ι → α → Bool) (i : ι),
    (∀ j, j ≠ i → a j = b j) →
      ∀ x, holds (merged a b) x ↔ holds a x ∨ holds b x

def allowed (letters : Rotation.Word) (g : Group Char) : Bool :=
  Catalog.cycles.any fun c => (letters.filter g).all c.contains

def Monotone : Prop :=
  ∀ letters : Rotation.Word, downward (allowed letters)

def pinned (fixed choices : Rotation.Word) (g : Group Char) :=
  allowed (fixed ++ choices) (fun i => fixed.contains i || g i)

def WithBase : Prop :=
  ∀ (fixed choices : Rotation.Word), fixed ⊆ Catalog.glyphs → choices ⊆ Catalog.glyphs →
    downward (pinned fixed choices) ∧ ∀ g,
      (pinned fixed choices g ↔ Catalog.Allowed (fixed ++ choices.filter g))

end Zodiac.Regions
