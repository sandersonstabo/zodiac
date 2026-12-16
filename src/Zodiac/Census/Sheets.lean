import Zodiac.Census.Permit

namespace Zodiac.Census

open Rotation Runs Counting Window Inverse Terms Projection Amend Omission
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

abbrev Rule := Bool → Bool → Key Char → Prop

structure Totals where
  rawFive : Nat
  rawSix : Nat
  floorFive : Nat
  floorSix : Nat

def Totals.value (p : Totals) (pad extend : Bool) :=
  if pad then if extend then p.floorSix else p.floorFive
  else if extend then p.rawSix else p.rawFive

def Measured (P : Rule) (u : Totals) :=
  ∀ pad extend, Counts (P pad extend) (u.value pad extend)

instance : Add Totals :=
  ⟨fun x y => ⟨x.rawFive+y.rawFive,x.rawSix+y.rawSix,x.floorFive+y.floorFive,x.floorSix+y.floorSix⟩⟩

instance : Sub Totals :=
  ⟨fun x y => ⟨x.rawFive-y.rawFive,x.rawSix-y.rawSix,x.floorFive-y.floorFive,x.floorSix-y.floorSix⟩⟩

variable {P Q : Rule} {a b c : Totals}

theorem Measured.cast (h : Measured P a) (eq : ∀ p e k, P p e k ↔ Q p e k) :
    Measured Q a := fun p e => (h p e).cast (eq p e)

theorem Measured.add (h : Measured P a) (g : Measured Q b) (d : ∀ p e k, P p e k → Q p e k → False) :
    Measured (fun p e k => P p e k ∨ Q p e k) (a+b) := by
  intro p e
  apply ((h p e).add (g p e) (d p e)).adjust
  cases p <;> cases e <;> rfl

theorem Measured.sub (h : Measured P a) (g : Measured Q b) (d : ∀ p e k, Q p e k → P p e k) :
    Measured (fun p e k => P p e k ∧ ¬ Q p e k) (a-b) := by
  intro p e
  apply ((h p e).sub (g p e) (d p e)).adjust
  cases p <;> cases e <;> rfl

structure Sheet where
  needs : List Goal
  supply : Deck

def Sheet.checked (s : Sheet) (n : Nat) := parallel s.needs s.supply && number s.needs s.supply == n

def Sheet.all (f : Bool → Bool → Sheet) (a : Totals) :=
  ((f false false).checked a.rawFive && (f false true).checked a.rawSix) &&
    ((f true false).checked a.floorFive && (f true true).checked a.floorSix)

def Sheet.raw (f : Bool → Sheet) (n m : Nat) :=
  (f false).checked n && (f true).checked m

theorem Sheet.parts (s : Sheet) (ok : s.checked n) : Counts (marks s.needs s.supply) n := by
  rw [checked,Bool.and_eq_true_iff,beq_iff_eq] at ok
  exact counted ok

theorem measure (f : Bool → Bool → Sheet) (ok : Sheet.all f a)
    (spec : ∀ p e k, marks (f p e).needs (f p e).supply k ↔ P p e k) : Measured P a := by
  intro p e
  have proof : (f p e).checked (a.value p e) := by
    simp only [Sheet.all,Bool.and_eq_true_iff] at ok
    cases p <;> cases e
    · exact ok.1.1
    · exact ok.1.2
    · exact ok.2.1
    exact ok.2.2
  exact ((f p e).parts proof).cast (spec p e)

theorem original (f : Bool → Sheet) (ok : Sheet.raw f n i)
    (spec : ∀ p e k, (p = false ∧ marks (f e).needs (f e).supply k) ↔ P p e k) :
    Measured P ⟨n,i,0,0⟩ := by
  intro p e
  apply Counts.cast _ (spec p e)
  cases p
  · have proof : (f e).checked ((Totals.mk n i 0 0).value false e) := by
      cases e
      · exact (Bool.and_eq_true_iff.mp ok).1
      exact (Bool.and_eq_true_iff.mp ok).2
    apply ((f e).parts proof).cast
    intro k
    simp
  cases e <;> exact Counts.empty (fun _ h => Bool.noConfusion h.1)

end Zodiac.Census
