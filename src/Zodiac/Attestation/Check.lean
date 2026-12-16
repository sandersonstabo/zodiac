import Zodiac.Attestation.Chart

namespace Zodiac.Attestation

open Rotation Runs Window Inverse
open Conjunction (short matchesKey)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws : List Word}

def gap := "AENz0K0 0[NAM".toList
def triples := [text "LEFT".toList,text "REST".toList,text "WEST".toList]
def skip := "AENzK0M0[NAM".toList
def over (a : Char) := ["OVER".toList,[a,'U','N'],"USE".toList,"ON".toList]
def extraPair := [over 'F',over 'G']
def target (two : Bool) (p : Word) :=
  if two then [] else if p == gap then triples else if p == skip then extraPair else []

def agrees (two : Bool) (p : Word) := parse two p == target two p

def masks (j : Nat) := ((edits z13).drop (4*j)).take 4

def batch (two : Bool) (j : Nat) := (masks j).all (agrees two)

theorem plain0 : batch false 0 = true := by decide +kernel
theorem plain1 : batch false 1 = true := by decide +kernel
theorem plain2 : batch false 2 = true := by decide +kernel
theorem plain3 : batch false 3 = true := by decide +kernel
theorem plain4 : batch false 4 = true := by decide +kernel
theorem plain5 : batch false 5 = true := by decide +kernel
theorem plain6 : batch false 6 = true := by decide +kernel
theorem plain7 : batch false 7 = true := by decide +kernel
theorem plain8 : batch false 8 = true := by decide +kernel
theorem plain9 : batch false 9 = true := by decide +kernel
theorem plain10 : batch false 10 = true := by decide +kernel
theorem plain11 : batch false 11 = true := by decide +kernel
theorem plain12 : batch false 12 = true := by decide +kernel
theorem plain13 : batch false 13 = true := by decide +kernel

theorem plain (j : Nat) (lt : j < 14) : batch false j = true := by
  have cut : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
  rcases cut with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact plain0
  · exact plain1
  · exact plain2
  · exact plain3
  · exact plain4
  · exact plain5
  · exact plain6
  · exact plain7
  · exact plain8
  · exact plain9
  · exact plain10
  · exact plain11
  · exact plain12
  · exact plain13

theorem other0 : batch true 0 = true := by decide +kernel
theorem other1 : batch true 1 = true := by decide +kernel
theorem other2 : batch true 2 = true := by decide +kernel
theorem other3 : batch true 3 = true := by decide +kernel
theorem other4 : batch true 4 = true := by decide +kernel
theorem other5 : batch true 5 = true := by decide +kernel
theorem other6 : batch true 6 = true := by decide +kernel
theorem other7 : batch true 7 = true := by decide +kernel
theorem other8 : batch true 8 = true := by decide +kernel
theorem other9 : batch true 9 = true := by decide +kernel
theorem other10 : batch true 10 = true := by decide +kernel
theorem other11 : batch true 11 = true := by decide +kernel
theorem other12 : batch true 12 = true := by decide +kernel
theorem other13 : batch true 13 = true := by decide +kernel

theorem other (j : Nat) (lt : j < 14) : batch true j = true := by
  have cut : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
  rcases cut with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact other0
  · exact other1
  · exact other2
  · exact other3
  · exact other4
  · exact other5
  · exact other6
  · exact other7
  · exact other8
  · exact other9
  · exact other10
  · exact other11
  · exact other12
  · exact other13

end Zodiac.Attestation
