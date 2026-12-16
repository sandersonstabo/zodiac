import Zodiac.Ambiguity.Exhaustion

namespace Zodiac.Ambiguity

open Rotation Runs Counting Window Inverse Terms
open Projection (grows respects selections selectedLength)
open Conjunction (short readOff sequence big)

set_option maxRecDepth 8192
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {ps : List Word} {p : Word} {event : Nat → Bool}

def tally (pad extend : Bool) (event : Nat → Bool) :=
  ways (Forward.options pad) event 0 0 (ladder pad extend)

def selected (pad extend : Bool) (event : Nat → Bool) (x : Word) :=
  ∃ n, classOf pad extend n x ∧ event n = true

theorem tallyCorrect (pad extend : Bool) (event : Nat → Bool) (zero : event 0 = false) :
    Size (selected pad extend event) (tally pad extend event) := by
  have baseCount := count (Forward.options pad) event (nested pad extend) (by simp)
  apply (baseCount.image shortText (fun _ h _ g => unique h.1 g.1)).transport
  intro x
  constructor
  · rintro ⟨v,h,rfl⟩
    exact ⟨_,availability h.1,h.2⟩
  rintro ⟨n,h,g⟩
  have positive : 0 < n := Nat.pos_of_ne_zero (fun z => by rw [z,zero] at g; contradiction)
  obtain ⟨a,f⟩ := (nonzero h).mp positive
  obtain ⟨v,p,_,rfl⟩ := fromCandidate f
  have e := (availability p).unique h
  exact ⟨v,⟨p,e.symm ▸ g⟩,rfl⟩

def yes (n : Nat) := decide (0 < n)
def amount (n k : Nat) := decide (k = n)

theorem anyPositive (pad extend : Bool) : Size (compatible pad extend) (tally pad extend yes) := by
  apply (tallyCorrect pad extend yes rfl).transport
  intro x
  constructor
  · rintro ⟨n,h,t⟩
    exact (nonzero h).mp (of_decide_eq_true t)
  intro h
  obtain ⟨a,f⟩ := h
  obtain ⟨v,p,_,rfl⟩ := fromCandidate f
  exact ⟨_,availability p,decide_eq_true ((nonzero (availability p)).mpr ⟨a,f⟩)⟩

theorem exactCount (pad extend : Bool) (n : Nat) (positive : 1 ≤ n) :
    Size (classOf pad extend n) (tally pad extend (amount n)) := by
  have zero : amount n 0 = false := decide_eq_false (by omega : ¬ 0 = n)
  apply (tallyCorrect pad extend _ zero).transport
  intro x
  constructor
  · rintro ⟨k,h,eq⟩
    exact (show k = n from of_decide_eq_true eq) ▸ h
  exact fun h => ⟨n,h,decide_eq_true rfl⟩

theorem bounded (h : classOf pad extend n x) : n ≤ 8 := by
  by_cases z : n = 0
  · omega
  obtain ⟨a,f⟩ := (nonzero h).mp (by omega)
  obtain ⟨v,p,_,rfl⟩ := fromCandidate f
  have e := (availability p).unique h
  have l : (Forward.options pad).length ≤ 8 := by cases pad <;> decide +kernel
  omega

end Zodiac.Ambiguity
