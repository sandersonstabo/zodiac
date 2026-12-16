import Zodiac.Terms.Bounds
import Zodiac.Terms.Pins
import Zodiac.Numbers.Statements

namespace Zodiac.Terms

open Rotation Runs Counting Window Inverse
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}

open Numbers (names)

def block (pad extend : Bool) (x y : Word) (r t : Nat) (l d : String) :=
  simultaneous pad extend x y ∧ position y angle r ∧ position y distance t ∧
  l ∈ names ∧ d ∈ names ∧ l.length ≤ r ∧ d.length ≤ t ∧
  (r+angle.length+d.length ≤ t ∨ t+distance.length+l.length ≤ r)

def penalty : Word → Word → Nat
  | a :: u,b :: v => (if a = b then 0 else 1) + penalty u v
  | u,v => u.length+v.length

def cost (y : Word) (r : Nat) (l : String) :=
  penalty l.toList ((y.take r).drop (r-l.length))

def minimum (pad : Bool) := if pad then 1 else 2

def Lower : Prop :=
  ∀ pad extend x y r t l d, block pad extend x y r t l d →
    t = 3 ∧ d.length = 3 ∧ minimum pad ≤ cost y t d ∧
    (cost y t d ≤ 1 → pad = true ∧ d = "SIX" ∧ atPos y 2 = 'X')

def Tight : Prop :=
  ∀ pad extend, ∃ x y r t l d, block pad extend x y r t l d ∧
    cost y r l = 0 ∧ cost y t d = minimum pad

def thirds := ["ONE","TWO","SIX","TEN"]

def prefixBound (pad : Bool) (b c : Char) (d : String) :=
  minimum pad ≤ penalty d.toList ['S',b,c] ∧
  (penalty d.toList ['S',b,c] ≤ 1 → pad = true ∧ d = "SIX" ∧ c = 'X')

instance (pad : Bool) (b c : Char) (d : String) : Decidable (prefixBound pad b c d) := by
  unfold prefixBound
  infer_instance

theorem prefixTable (pad : Bool) : ∀ b ∈ lone true ++ long, ∀ c ∈ useBoth pad,
    ∀ d ∈ thirds, prefixBound pad b c d := by
  cases pad <;> decide +kernel

theorem lengths : ∀ s ∈ names, 3 ≤ s.length ∧ (s.length = 3 → s ∈ thirds) := by decide +kernel

theorem forcedStart {l d : String} (b : block pad extend x y r t l d) :
    t = 3 ∧ d.length = 3 ∧ atPos x 0 = 'S' := by
  obtain ⟨s,left,right,hl,hd,low,high,order⟩ := b
  have non : apart angle distance r t := by unfold apart; omega
  have c := upper s non left right
  have q : ∀ a ∈ nine, 14 ≤ a.1 ∧ a.1 ≤ 19 ∧ (a.2 = 3 ∨ a.2 = 11) := by decide +kernel
  obtain ⟨one,two,three⟩ := q _ c
  change 14 ≤ r at one
  change r ≤ 19 at two
  change t = 3 ∨ t = 11 at three
  have size := (lengths l hl).1
  have size' := (lengths d hd).1
  change r+7+d.length ≤ t ∨ t+6+l.length ≤ r at order
  have eq : t = 3 := by omega
  exact ⟨eq,by omega,((repeated _ _ _ _ _ _ s non left right).2.2.1 eq).1⟩

theorem lower : Lower := by
  intro pad extend x y r t l d b
  obtain ⟨rfl,len,cap⟩ := forcedStart b
  have name := (lengths d b.2.2.2.2.1).2 len
  obtain ⟨k,w,rfl,p,q⟩ := b.1
  rw [← w.2.2.2] at cap
  have one : k 'C' = 'S' := (Inverse.starts w).1.trans cap
  have two : k '9' ∈ lone true ++ long := bands w p q '9' (by decide +kernel)
  have mem : 'J' ∈ z13 ++ z32 := by decide +kernel
  have three : k 'J' ∈ useBoth pad := (allowed pad _ (w.1 _ mem)).1.mpr
    ⟨available p _ mem,available q _ mem⟩
  have rule := prefixTable pad _ two _ three _ name
  refine ⟨rfl,len,?_⟩
  unfold cost
  rw [len,Nat.sub_self,List.drop_zero]
  change prefixBound pad (k '9') (k 'J') d at rule
  unfold prefixBound at rule
  rw [← one] at rule
  exact rule

end Zodiac.Terms
