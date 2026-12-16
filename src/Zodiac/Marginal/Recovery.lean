import Std

namespace Zodiac.Marginal.Recovery

abbrev Vector := Char → Nat

def residual (target : Char) (scale : Nat) (p : Vector) (a : Char) :=
  if a = target then scale - p a else p a

def dot (xs : List Char) (u v : Vector) := (xs.map fun a => u a * v a).sum

def loss (xs : List Char) (target : Char) (scale : Nat) (p q : Vector) :=
  dot xs (residual target scale p) (residual target scale q)

def total (ps : List Vector) (a : Char) := (ps.map (fun p => p a)).sum

def independent (xs : List Char) (target : Char) (scale : Nat) (ps qs : List Vector) :=
  (ps.map fun p => (qs.map fun q => loss xs target scale p q).sum).sum

def Formula : Prop :=
  ∀ (xs : List Char) (t : Char), t ∉ xs →
    ∀ (d : Nat) (u v : Vector), u t ≤ d → v t ≤ d →
    loss (t::xs) t d u v + d * u t + d * v t = d*d + dot (t::xs) u v

def Average : Prop :=
  ∀ (xs : List Char) (t : Char) (d : Nat) (ps : List Vector), (∀ p ∈ ps, p t ≤ d) →
    independent xs t d ps ps = loss xs t (ps.length*d) (total ps) (total ps)

def Excess : Prop :=
  ∀ (xs : List Char) (t : Char) (d : Nat) (ps : List Vector),
    independent xs t d ps ps ≤ ps.length * (ps.map fun p => loss xs t d p p).sum

def rotation (i j : Fin 5) : Fin 5 := ⟨(i.val + j.val) % 5, Nat.mod_lt _ (by decide)⟩

def Displacement : Prop :=
  ∀ {α : Type} (f : Fin 5 → α), (∀ i j, f i = f j → i = j) →
    ∀ i j, j ≠ 0 → f (rotation i j) ≠ f i

end Zodiac.Marginal.Recovery
