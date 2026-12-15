import Zodiac.Completion.Statements

namespace Zodiac.Alternation

open Rotation Completion

def Alternates (w : Word) :=
  ∀ a ∈ w, ∀ b ∈ w, a ≠ b → ¬ List.IsInfix [a,a] (retain [a,b] w)

def Spans (w : Word) :=
  ∀ (a : Char) (between : Word), List.IsInfix (a :: between ++ [a]) w → w ⊆ a :: between

def PairCriterion : Prop := ∀ w, Follows w ↔ Alternates w

def SpanCriterion : Prop := ∀ w, Follows w ↔ Spans w

def Conflict (w : Word) (a b : Char) :=
  a ≠ b ∧ b ∈ w ∧ List.IsInfix [a,a] (retain [a,b] w)

def KeyCriterion : Prop :=
  ∀ w : Word, ∀ g : Key Char, (∀ l, Follows (project g l w)) ↔
    (∀ a b, Conflict w a b → g a ≠ g b)

end Zodiac.Alternation
