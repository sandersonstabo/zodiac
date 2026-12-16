import Zodiac.Marginal.Bundles

namespace Zodiac.Marginal.Tensor

open Rotation

structure Common where
  h : Char
  a : Char
  m : Char
  e : Char
  z : Char

def row (c : Common) : Word := [c.h,c.a,c.m,c.e,c.z]

def key (c : Common) (n o b : Char) : PairChoice := ⟨⟨c.z,o,b⟩,⟨n,c.a,c.m⟩,c.e,c.h⟩

def prefixMass (p : Language) (k : Nat) (cue : Word) (c : Common) (o n : Char) :=
  ((List.range 5).map (factor p k cue [c.a,c.e,n,c.z,o])).prod

def term (p : Language) (k : Nat) (a b c d e : Char) :=
  p ([d,c,b,a].take k).reverse e

def connection (p : Language) (k : Nat) (e z o n b : Char) :=
  term p k e n z o b * term p k n z o b o

def center (p : Language) (k : Nat) (z m h o b : Char) :=
  term p k z o b o m * term p k o b o m o * term p k b o m o h

def ending (p : Language) (k : Nat) (m h a o n : Char) :=
  term p k o m o h n * term p k m o h n a * term p k o h n a m

def language (p : Language) (k : Nat) (cue : Word) (c : Common) (n o b : Char) :=
  messageMass p k cue (fun _ => 1) (key c n o b)

def Factorization : Prop :=
  ∀ (p : Language) (k : Nat), k ≤ 4 → ∀ (cue : Word) (c : Common) (n o b : Char),
    language p k cue c n o b =
      prefixMass p k cue c o n * ending p k c.m c.h c.a o n *
      (connection p k c.e c.z o n b * center p k c.z c.m c.h o b)

def sumBy (xs : Word) (f : Char → Nat) := (xs.map f).sum

def collide (n o b : Char) : Bool := n == o || n == b || o == b

def matrix (p : Language) (k : Nat) (e z o n b : Char) :=
  if collide n o b then 0 else connection p k e z o n b

def product (p : Language) (k : Nat) (cue : Word) (c : Common) (w : Char → Nat) :=
  let xs := available (row c)
  sumBy xs fun o => w o * sumBy xs fun n =>
    w n * prefixMass p k cue c o n * ending p k c.m c.h c.a o n *
    sumBy xs fun b => w b * center p k c.z c.m c.h o b * matrix p k c.e c.z o n b

def singleton (p : Language) (k : Nat) (cue : Word) (c : Common) (w : Char → Nat) (o n b : Char) :=
  if collide n o b then 0 else w n * w o * w b * language p k cue c n o b

def direct (p : Language) (k : Nat) (cue : Word) (c : Common) (w : Char → Nat) :=
  let xs := available (row c)
  sumBy xs fun o => sumBy xs fun n => sumBy xs (singleton p k cue c w o n)

def ExactProduct : Prop :=
  ∀ (p : Language) (k : Nat), k ≤ 4 → ∀ (cue : Word) (c : Common) (w : Char → Nat),
    product p k cue c w = direct p k cue c w

def Feasible : Prop :=
  ∀ (c : Common) (n o b : Char), injective (key c n o b) ↔
    selection Partial.alphabet 5 (row c) ∧
    n ∈ available (row c) ∧ o ∈ available (row c) ∧ b ∈ available (row c) ∧ collide n o b = false

def Bound : Prop :=
  ∀ (p : Language) (k : Nat), k ≤ 4 → ∀ (cue : Word) (c : Common) (w : Char → Nat) (scale : Nat),
    (∀ a, w a ≤ scale) →
    product p k cue c w ≤ scale ^ 3 * product p k cue c (fun _ => 1)

end Zodiac.Marginal.Tensor
