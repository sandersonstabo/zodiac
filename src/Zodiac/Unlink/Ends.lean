import Zodiac.Unlink.Classification
import Zodiac.Outside.Closing

namespace Zodiac.Unlink

open Rotation Runs Window Inverse
open Conjunction (begins target)
open Attestation (utterance lexicon first second)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws vs ls rs : List Word}

open Outside (beginning ending exact Fills start)

def joint (pad : Bool) (v : Word) (form : Option Char) (ws : List Word) (x y : Word) :=
  form ∈ Conjunction.menu pad ∧ reading pad v form ws x ∧
  ∃ k, pair pad v form k ∧ z13.map k = x ∧ z32.map k = y

def Forced : Prop :=
  ∀ pad v form ws x y, joint pad v form ws x y → exact (ending y) →
    (ending y).take 4 = x.take 4 ∧ atPos y 0 = 'O' ∧ (beginning y).count 'O' = 3

def Incompatible : Prop :=
  ∀ pad v form ws x y, joint pad v form ws x y → ¬(exact (beginning y) ∧ exact (ending y))

def equalSizes := "CGJKLMOQSVXZ".toList

def close (a b : Char) := [' ',a,' ',b,' ',' ',' ']

theorem startsU : ∀ w ∈ Outside.parse (close 'U' 'W'),
    atPos w 0 ∈ equalSizes → atPos w 2 ≠ 'N' → w.take 4 = "OUTW".toList := by
  decide +kernel

theorem startsV : ∀ w ∈ Outside.parse (close 'V' 'R'),
    atPos w 0 ∈ equalSizes → w.take 4 = "OVER".toList := by
  decide +kernel

theorem sameSize (h : pair pad v form k) : k 'C' ∈ equalSizes := by
  obtain ⟨alpha,s,_,a,b,_⟩ := h
  obtain ⟨one,two,_⟩ := (fitsBoth s pad).mp ⟨a,b⟩
  have m : (0,25) ∈ pairs := by decide +kernel
  have eq := (one _ m).trans (two _ m).symm
  have g : small pad (k 'C') = large pad (k 'C') := Nat.add_left_cancel eq
  have t : ∀ c ∈ Partial.alphabet, small pad c = large pad c → 0 < small pad c → c ∈ equalSizes := by
    cases pad <;> decide +kernel
  have seen : 'C' ∈ z13 ++ z32 := by decide +kernel
  exact t _ (alpha _ seen) g (available a _ seen)

theorem excludesN (h : pair pad v none k) : k 'L' ≠ 'N' := by
  intro e
  have m : none ∈ Conjunction.menu pad := .head _
  have b := bound h m 'N'
  have a := (fixed h m).2
  have p := List.count_pos_iff.mpr (List.mem_map.mpr
    ⟨'M',by decide +kernel,a⟩ : 'N' ∈ signs.map k)
  have r := List.count_pos_iff.mpr (List.mem_map.mpr
    ⟨'L',by decide +kernel,e⟩ : 'N' ∈ "CLPW".toList.map k)
  rw [show (Conjunction.fee none).count 'N' = 3 by decide +kernel,
    show sharedSize pad 'N' = 4 by cases pad <;> decide +kernel] at b
  omega

theorem endWords (k : Key Char) : Fills (close (k 'E') (k 'z')) (ending (z32.map k)) := by
  change Fills (close (k 'E') (k 'z')) [k 'C',k 'E',k 'L',k 'z',k 'P',k 'W',k '9']
  exact .cons (.inl rfl) (.cons (.inr rfl) (.cons (.inl rfl) (.cons (.inr rfl)
    (.cons (.inl rfl) (.cons (.inl rfl) (.cons (.inl rfl) .nil))))))

end Zodiac.Unlink
