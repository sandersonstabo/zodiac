import Zodiac.Forward.Charge
import Zodiac.Forward.Right

namespace Zodiac.Forward

open Rotation Runs Counting Window Inverse Terms
open Grammar (Expr choices term)

set_option maxRecDepth 8192
set_option maxHeartbeats 94000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b : Char}
variable {q p : Expr} {d : String}

def startsAt (d : String) (p : Expr) := d.toList ++ p.1.toList

theorem choicesAtEnd (s : simultaneous pad extend x y) (h : Terms.position y u j)
    (e : Near (tail d p) u) (hj : j ∈ [21,22,23,24]) (hd : d ∈ joins) (hp : p ∈ choices "AN") :
    ∃ m ∈ edits (ending true p.2), ∃ a, u = startsAt d p ++ fill m a ∧
      (j,d,p) ∈ laterList ∧ allowed m (j+(startsAt d p).length) := by
  have len := (lengths e).1
  rw [lastForm] at e
  have bad : ¬ ∃ r, u = r ++ (ending true p.2).tail ∧ (startsAt d p).length ≤ r.length := by
    rintro ⟨r,rfl,t⟩
    have loc := lowerLocated s (splitPos h).2
    have all : ∀ b ∈ [true,false], ∀ i ∈ locations false (ending true b).tail, i < 26 := by
      decide +kernel
    have bound := all _ (flagList _) _ loc
    have lb := (show ∀ n ∈ [21,22,23,24], 21 ≤ n by decide +kernel) _ hj
    have sl := (show ∀ t ∈ joins, 3 ≤ t.length by decide +kernel) _ hd
    have near := Grammar.names.2 p hp
    rw [startsAt,List.length_append,String.length_toList,String.length_toList] at t
    omega
  obtain ⟨m,mn,a,rfl⟩ := decompose e bad
  refine ⟨m,mn,a,rfl,checkedEnd _ hp _ hj _ hd ⟨?_,Grammar.lowerBand s (splitPos h).1⟩,
    validMask s (splitPos h).2⟩
  have := h.1
  omega

def samples (w : Word) := if ' ' ∈ w then Partial.alphabet else ['A']

theorem representative (s : simultaneous pad extend x y) (h : Terms.position y (u ++ fill w a) i) :
    ∃ b ∈ samples w, fill w a = fill w b := by
  unfold samples
  split
  · exact ⟨a,filled s h (by assumption),rfl⟩
  have n : clean w := by assumption
  exact ⟨'A',by decide +kernel,by rw [literal n,literal n]⟩

def finalText := "PLUSONEINC".toList

theorem certifyEnd (pad : Bool) :
    ∀ t ∈ laterList, ∀ m ∈ edits (ending true t.2.2.2),
      let u := startsAt t.2.1 t.2.2
      allowed m (t.1+u.length) → ∀ b ∈ samples m, eligible pad t.1 (u ++ fill m b) →
      (t.1,t.2.1,t.2.2,u ++ fill m b) = (22,"PLUS",("ONE",false),finalText) := by
  cases pad <;> decide +kernel

theorem forcedTail (s : simultaneous pad extend x y) (h : Terms.position y u j)
    (e : Near (tail d p) u) (hj : j ∈ [21,22,23,24]) (hd : d ∈ joins) (hp : p ∈ choices "AN") :
    (j,d,p,u) = (22,"PLUS",("ONE",false),finalText) := by
  obtain ⟨m,f,a,rfl,t,n⟩ := choicesAtEnd s h e hj hd hp
  obtain ⟨b,bm,eq⟩ := representative s h
  rw [eq] at h ⊢
  exact certifyEnd pad _ t _ f n _ bm (force s h)

end Zodiac.Forward
