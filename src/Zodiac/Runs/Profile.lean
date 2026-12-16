import Zodiac.Runs.Restore
import Zodiac.Capacities.Statements

namespace Zodiac.Runs

open Rotation

abbrev SizeProfile := Char → Nat

def early : SizeProfile := fun c => (Lapses.key.map Prod.snd).count c
def late : SizeProfile := fun c => (Capacities.later.map Prod.snd).count c

def sized (k : Key Char) (p : SizeProfile) (a : Char) (t : Nat) :=
  ∀ b, ∃ w : Word, w.Nodup ∧ w.length = p b ∧ Fragment w (project k b z32) ∧
    (if b = a then
      Fragment w (project k b (z13.take t)) ∧ Fragment w (project k b (z13.drop t))
    else Fragment w (project k b z13))

def selected (k : Key Char) (p : SizeProfile) :=
  p (k 'A') = 2 ∧ p (k 'N') = 2 ∧ p (k '0') = 2 ∧ 2 ≤ p (k 'E') ∧ 2 ≤ p (k 'K') ∧
    (k 'E' = k 'K' → 4 ≤ p (k 'E'))

def twoSlots (p : SizeProfile) := Partial.alphabet.filter (fun a => p a == 2)

def groupLetters (k : Key Char) := [k 'A', k 'N', k '0']

def Membership (k : Key Char) (p : SizeProfile) :=
  (groupLetters k).Nodup ∧ groupLetters k ⊆ twoSlots p ∧
  ((z13.map k).filter (fun a => (twoSlots p).contains a)).length ≥ 11

def TightSizes : Prop :=
  (∀ (k : Key Char) (p : SizeProfile) a t, alphabetic k → t ≤ 13 → sized k p a t →
    ∀ i j, run k i j 5 → selected k p ∧ Membership k p) ∧
  twoSlots early = "DFH".toList ∧ twoSlots late = "BPWY".toList ∧
  (∀ (k : Key Char), selected k early → ¬ selected k late)

end Zodiac.Runs
