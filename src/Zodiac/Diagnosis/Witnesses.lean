import Zodiac.Diagnosis.Exact

namespace Zodiac.Diagnosis

open Rotation Controls Overlap

set_option maxRecDepth 32768
set_option maxHeartbeats 108000000
set_option synthInstance.maxSize 2048

variable {α : Type} [DecidableEq α] {k : Key α} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

structure Case where
  d : Code
  left : Nat
  right : Nat
  site : Nat

def casesOf : List Case :=
  [⟨.first,217,246,29⟩,⟨.first,255,197,10⟩,⟨.first,257,197,10⟩,
   ⟨.printed,302,249,7⟩,⟨.printed,303,249,7⟩]

def Case.short (p : Case) := sample p.d p.left
def Case.long (p : Case) := window p.d p.right
def Case.letter (p : Case) := decode p.d
def Case.changed (p : Case) (i : Nat) := p.long.eraseIdx i

def FalsePositive : Prop :=
  ∀ p ∈ casesOf,
    separate p.left p.right = true ∧ matchesShape p.long = true ∧
    five p.short p.long = true ∧ p.site < p.long.length ∧
    p.long.count (p.long.getD p.site ' ') = 2 ∧
    ∀ i, ∀ k, p.short.map k = p.short.map p.letter →
      (p.changed i).map k = (p.changed i).map p.letter →
      (joint p.short (p.changed i) k ↔ i = p.site)

def triple (k : Key Char) (x y : Word) (a b c : Char) :=
  b ≠ c ∧ k a = k b ∧ k a = k c ∧
  retain [a,b,c] x = [a,b] ∧ List.IsPrefix [a,c] (retain [a,b,c] y)

def denies (k : Key Char) (x y : Word) :=
  doublet k x y 'S' '8' ∨ doublet k x y 'S' 'G' ∨ doublet k x y '8' 'S' ∨
  doublet k x y 'c' '|' ∨ triple k x y 'G' '8' 'S' ∨
  triple k x.reverse y.reverse 'G' 'S' '8' ∨ triple k x y '|' 'B' 'c'

instance (k : Key Char) (x y : Word) : Decidable (denies k x y) := by
  unfold denies triple
  infer_instance

end Zodiac.Diagnosis
