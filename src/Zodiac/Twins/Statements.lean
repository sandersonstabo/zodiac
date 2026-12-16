import Zodiac.Copied.Classification

namespace Zodiac.Twins

open Rotation Overlap Copied

set_option maxRecDepth 32768
set_option maxHeartbeats 86000000
set_option synthInstance.maxSize 2048

variable {α : Type} [DecidableEq α] {k : Key α} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

def same (k : Key α) (y z : Word) := ∀ a, project k a y = project k a z

def Characterization : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : Key α) (u v w : Word) (c : Char), c ∉ v →
    (same k (u ++ v ++ c::w) (u ++ c::(v++w)) ↔ project k (k c) v = [])

def Invariance : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : Key α) (x y z : Word),
    same k y z → (joint x y k ↔ joint x z k)

def block (u v w : Word) (c : Char) := u ++ c::(v++c::w)

def UniquePair : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : Key α) (x u v w : Word) (c d : Char),
    d ∈ x → d ≠ c → k d = k c → project k (k c) v = [] →
    joint x (u++v++c::w) k →
    ¬ joint x (block u v w c) k ∧
    ∀ i, joint x ((block u v w c).eraseIdx i) k ↔
      i = u.length ∨ i = u.length + 1 + v.length

def other := z32.eraseIdx 13
def literal := "THIRTIYTWORADIANSANDAQUARTERINCH".toList
def alternate := "THIRTIYTWORADANSANDAQUARTERINCH".toList

def Endpoints : Prop :=
  ∀ (k : Key Char) z, works k z →
    z32.map k = literal ∧ other.map k = alternate ∧ same k repaired other ∧
    (∀ i, joint z13 (z32.eraseIdx i) k ↔ i = 5 ∨ i = 13) ∧
    (∀ i, works k (z32.eraseIdx i) ↔ i = 5)

end Zodiac.Twins
