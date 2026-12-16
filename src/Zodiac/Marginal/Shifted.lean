import Zodiac.Marginal.Product

namespace Zodiac.Marginal.Tensor.Shifted

open Rotation

def exchanged (c : Common) (n o b : Char) : Word :=
  [c.a,c.e,n,c.z,o,b,o,c.m,o,n,c.h,c.a,c.m]

def Move : Prop :=
  ∀ (c : Common) (n o b : Char),
    let xs := (key c n o b).plain
    exchanged c n o b = (xs.set 9 (xs[10]?.getD ' ')).set 10 (xs[9]?.getD ' ')

def mass (p : Language) (k : Nat) (cue : Word) (c : Common) (n o b : Char) :=
  ((List.range 13).map (factor p k cue (exchanged c n o b))).prod

def Factorization : Prop :=
  ∀ (p : Language) (k : Nat), k ≤ 4 → ∀ (cue : Word) (c : Common) (n o b : Char),
    mass p k cue c n o b =
      prefixMass p k cue c o n * ending p k c.m n c.a o c.h *
      (connection p k c.e c.z o n b * center p k c.z c.m n o b)

def product (p : Language) (k : Nat) (cue : Word) (c : Common) (w : Char → Nat) :=
  let xs := available (row c)
  sumBy xs fun o => w o * sumBy xs fun n =>
    w n * prefixMass p k cue c o n * ending p k c.m n c.a o c.h *
    sumBy xs fun b => w b * center p k c.z c.m n o b * matrix p k c.e c.z o n b

def direct (p : Language) (k : Nat) (cue : Word) (c : Common) (w : Char → Nat) :=
  let xs := available (row c)
  sumBy xs fun o => sumBy xs fun n => sumBy xs fun b =>
    if collide n o b then 0 else w n * w o * w b * mass p k cue c n o b

def ExactProduct : Prop :=
  ∀ (p : Language) (k : Nat), k ≤ 4 → ∀ (cue : Word) (c : Common) (w : Char → Nat),
    product p k cue c w = direct p k cue c w

def JointBound : Prop :=
  ∀ (p : Language) (k : Nat), k ≤ 4 → ∀ (cue : Word) (c : Common) (w : Char → Nat) (scale : Nat),
    (∀ a, w a ≤ scale) →
    product p k cue c w + Tensor.product p k cue c w ≤
      scale ^ 3 * (product p k cue c (fun _ => 1) + Tensor.product p k cue c (fun _ => 1))

end Zodiac.Marginal.Tensor.Shifted
