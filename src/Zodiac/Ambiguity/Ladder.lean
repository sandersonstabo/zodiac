import Zodiac.Ambiguity.Count

namespace Zodiac.Ambiguity

open Rotation Runs Counting Window Inverse Terms
open Projection (grows respects selections selectedLength)
open Conjunction (short readOff sequence big)

set_option maxRecDepth 8192
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {ps : List Word} {p : Word} {event : Nat → Bool}

def base := some 'G'
def shortText (v : Word) := readOff base v

def openPool (pad : Bool) := (useBoth pad).filter (· ∉ "NCDH".toList)

def ladder (pad extend : Bool) :=
  let hi := big base
  let lo := openPool pad
  ["O".toList,"OR".toList,"ORW".toList,hi,hi,if extend then hi else lo,lo,lo]

theorem height (pad extend : Bool) : (ladder pad extend).length = 8 := rfl

theorem nested (pad extend : Bool) : grows [] (ladder pad extend) := by
  cases pad <;> cases extend <;> simp only [ladder,grows] <;> decide +kernel

def erase (a : Char) (ps : List Word) := ps.map (fun p => p.filter (· != a))

theorem cutoff (pad extend : Bool) : ∀ a ∈ Forward.options pad,
    Conjunction.sets pad extend (some a) = erase a (ladder pad extend) := by
  cases pad <;> cases extend <;> decide +kernel

theorem remaining (a : Char) (ps : List Word) (v : Word) :
    respects (erase a ps) v ↔ respects ps v ∧ a ∉ v := by
  induction ps generalizing v with
  | nil =>
    cases v <;> simp [erase,respects]
  | cons p ps ih =>
    cases v with
    | nil => simp [erase,respects]
    | cons b v =>
      change b ∈ p.filter (· != a) ∧ respects (erase a ps) v ↔ (b ∈ p ∧ respects ps v) ∧ a ∉ b::v
      rw [ih]
      simp only [List.mem_filter,bne_iff_ne,List.mem_cons,not_or]
      grind

def permitted (pad extend : Bool) (v : Word) := selections [] (ladder pad extend) v

theorem reduce (m : a ∈ Forward.options pad) :
    selections [] (Conjunction.sets pad extend (some a)) v ↔ permitted pad extend v ∧ a ∉ v := by
  rw [cutoff _ _ _ m]
  simp only [permitted,selections,remaining,and_assoc]

theorem extent (h : permitted pad extend v) : v.length = 8 :=
  (selectedLength h.2).trans (height ..)

theorem occurrence (len : v.length = 8) : a ∈ shortText v ↔ a ∈ v := by
  obtain ⟨k,rfl⟩ := Conjunction.recover len base
  rw [shortText,Conjunction.readKey]
  have sub : z13 ⊆ sequence base ∧ sequence base ⊆ z13 := by decide +kernel
  exact ⟨fun h => List.map_subset _ sub.1 h,fun h => List.map_subset _ sub.2 h⟩

end Zodiac.Ambiguity
