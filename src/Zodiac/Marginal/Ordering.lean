import Zodiac.Marginal.Bundles

namespace Zodiac.Marginal.Ordering

open Rotation Counting

def labels : Word := "[AMEz".toList

def edges (d : Nat) (s : Word) :=
  (s.zip (s.drop d)).filter fun (a,b) => labels.contains a && labels.contains b

def arrangements : Nat → Word → List Word
  | 0, _ => [[]]
  | n+1, xs => xs.flatMap fun x => (arrangements n (xs.erase x)).map (x :: ·)

def retained (s : Word) :=
  match s with
  | [a,b,c,d,e] =>
    let one := edges 1 z13
    let two := edges 2 z13
    (one.contains (a,b) || one.contains (b,c)) &&
    (two.contains (a,c) || two.contains (d,e))
  | _ => false

def four : List Word := ["[AMEz".toList,"AM[Ez".toList,"AEzM[".toList,"zAEM[".toList]

def Sites : Prop :=
  z32.filter (fun c => z13.contains c) = labels ∧
  edges 1 z13 = [('A','E'),('A','M')] ∧
  edges 2 z13 = [('E','z'),('M','['),('[','A')] ∧
  edges 1 z32 = [('[','A'),('A','M')] ∧
  edges 2 z32 = [('[','M'),('E','z')]

def Census : Prop :=
  Size (selection labels 5) 120 ∧
  Size (fun s => selection labels 5 s ∧ retained s) 4 ∧
  ∀ s, selection labels 5 s ∧ retained s ↔ s ∈ four

def sumBy {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

def Weights : Prop :=
  ∀ {α : Type} (xs : List α) (f g : α → Nat),
    (∀ a ∈ xs, g a ≤ f a) →
    sumBy xs (fun a => xs.length * g a) ≤ xs.length * sumBy xs f ∧
    sumBy xs (fun a => xs.length * f a) = xs.length * sumBy xs f ∧
    (∀ a ∈ xs, sumBy xs f = 0 → g a = 0)

def Rearrangement : Prop :=
  ∀ {α : Type} {xs ys : List α}, xs.Perm ys → ∀ f : α → Nat,
    sumBy xs f = sumBy ys f ∧ (xs.map f).prod = (ys.map f).prod

end Zodiac.Marginal.Ordering
