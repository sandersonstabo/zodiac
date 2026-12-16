import Zodiac.Marginal.Product

namespace Zodiac.Marginal.Leaders

open Rotation Tensor Counting

structure Frame where
  a : Char
  n : Char
  z : Char
  o : Char
  m : Char
  b : Char

def fixed (s : Frame) : Word := [s.a,s.n,s.z,s.o,s.m,s.b]

def linked (s : Frame) (e h : Char) : Common := ⟨h,s.a,s.m,e,s.z⟩

def entry (s : Frame) (e h : Char) := key (linked s e h) s.n s.o s.b

def letters (s : Frame) := available (fixed s)

def left (p : Language) (k : Nat) (cue : Word) (s : Frame) (e : Char) :=
  prefixMass p k cue (linked s e ' ') s.o s.n * connection p k e s.z s.o s.n s.b

def right (p : Language) (k : Nat) (s : Frame) (h : Char) :=
  ending p k s.m h s.a s.o s.n * center p k s.z s.m h s.o s.b

def weight (p : Language) (k : Nat) (cue : Word) (s : Frame) (e h : Char) :=
  language p k cue (linked s e h) s.n s.o s.b

def Feasibility : Prop :=
  ∀ (s : Frame) (e h : Char), injective (entry s e h) ↔
    selection Partial.alphabet 6 (fixed s) ∧ e ∈ letters s ∧ h ∈ letters s ∧ e ≠ h

def FrameCount : Prop :=
  Size (selection Partial.alphabet 6) 165765600 ∧
  (∀ s, selection Partial.alphabet 6 (fixed s) → (letters s).length = 20 ∧ (letters s).Nodup) ∧
  (∀ v : PairChoice, ∃ s e h, entry s e h = v)

def Separation : Prop :=
  ∀ p k, k ≤ 4 → ∀ cue s e h, weight p k cue s e h = left p k cue s e * right p k s h

def RowTotal : Prop :=
  ∀ p k, k ≤ 4 → ∀ cue s e, e ∈ letters s →
    sumBy ((letters s).erase e) (weight p k cue s e) =
      left p k cue s e * (sumBy (letters s) (right p k s) - right p k s e)

def Pruning : Prop :=
  ∀ p k, k ≤ 4 → ∀ cue s u v bound,
    (∀ e ∈ letters s, left p k cue s e ≤ u) →
    (∀ h ∈ letters s, right p k s h ≤ v) →
    ∀ e h, injective (entry s e h) → bound ≤ weight p k cue s e h →
      bound ≤ u * v ∧ bound ≤ left p k cue s e * v

end Zodiac.Marginal.Leaders
