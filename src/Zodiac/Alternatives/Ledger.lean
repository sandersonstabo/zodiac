import Zodiac.Alternatives.Filter

namespace Zodiac.Alternatives

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

set_option Elab.async false

structure Entry where
  term : String
  left : List Nat
  right : List Nat

def checked (v : List Entry) :=
  ∀ e ∈ v, choices angle e.term = e.left ∧ choices distance e.term = e.right

instance (v : List Entry) : Decidable (checked v) := by
  unfold checked
  infer_instance

def stage0 : List Entry := [
  ⟨"ZERO",[],[]⟩,
  ⟨"ONE",[8,10,13,14,15,16,17,18,19,20],[7,8,9,10,13,14,15,16,17,18]⟩,
  ⟨"TWO",[8,10,11,12,13,14,15,16,17,18,19,20],[8,10,11,12,13,14,15,16,17,18]⟩]

theorem row0 : checked stage0 := by decide +kernel

def stage1 : List Entry := [
  ⟨"THREE",[12,13,14,15,16,17,18],[]⟩,
  ⟨"FOUR",[9,11,12,13,14,15,16,17,18,19],[7,10,11,12,13,14,15,16,17]⟩,
  ⟨"FIVE",[11,13,14,15,16,17,18,19],[3,7,9,11,13,14,15,16,17]⟩]

theorem row1 : checked stage1 := by decide +kernel

def stage2 : List Entry := [
  ⟨"SIX",[],[]⟩,
  ⟨"SEVEN",[11,14,15,16,17,18],[11,14,15,16]⟩,
  ⟨"EIGHT",[10,11,13,14,15,16,17,18],[]⟩]

theorem row2 : checked stage2 := by decide +kernel

def stage3 : List Entry := [
  ⟨"NINE",[14,15,16,17,18,19],[9,14,15,16,17]⟩,
  ⟨"TEN",[8,10,12,13,14,15,16,17,18,19,20],[7,8,9,10,13,14,15,16,17,18]⟩,
  ⟨"ELEVEN",[10,12,14,15,16,17],[10,12,14,15]⟩]

theorem row3 : checked stage3 := by decide +kernel

def stage4 : List Entry := [
  ⟨"TWELVE",[9,10,12,13,14,15,16,17],[1,9,10,12,13,14,15]⟩,
  ⟨"THIRTEEN",[12,14,15],[]⟩,
  ⟨"FOURTEEN",[11,12,13,14,15],[10,11,12,13]⟩]

theorem row4 : checked stage4 := by decide +kernel

def stage5 : List Entry := [
  ⟨"FIFTEEN",[],[]⟩,
  ⟨"SIXTEEN",[],[]⟩,
  ⟨"SEVENTEEN",[11,14],[11]⟩]

theorem row5 : checked stage5 := by decide +kernel

def stage6 : List Entry := [
  ⟨"EIGHTEEN",[10,11,14,15],[]⟩,
  ⟨"NINETEEN",[15],[]⟩,
  ⟨"TWENTY",[8,12,14,15,16,17],[8,12,14,15]⟩]

theorem row6 : checked stage6 := by decide +kernel

def stage7 : List Entry := [
  ⟨"THIRTY",[8,12,14,15,16,17],[]⟩,
  ⟨"FORTY",[9,12,13,14,15,16,17,18],[6,9,11,12,13,14,15,16]⟩,
  ⟨"FIFTY",[],[]⟩]

theorem row7 : checked stage7 := by decide +kernel

def stage8 : List Entry := [
  ⟨"SIXTY",[],[]⟩,
  ⟨"SEVENTY",[7,11,14,15,16],[7,11,14]⟩,
  ⟨"EIGHTY",[8,10,11,13,14,15,16,17],[]⟩]

theorem row8 : checked stage8 := by decide +kernel

def stage9 : List Entry := [
  ⟨"NINETY",[8,14,15,16,17],[8,14,15]⟩,
  ⟨"HUNDRED",[],[]⟩]

theorem row9 : checked stage9 := by decide +kernel

def ledger : List Entry := (stage0 ++ (stage1 ++ (stage2 ++ (stage3 ++ (stage4 ++ (stage5 ++ (stage6 ++ (stage7 ++ (stage8 ++ stage9)))))))))

def lefts (v : List Entry) := v.flatMap fun e => e.left.map fun i => (i,e.term)
def rights (v : List Entry) := v.flatMap fun e => e.right.map fun i => (i,e.term)

theorem full : checked ledger := by
  simp only [ledger,checked,List.forall_mem_append]
  exact ⟨row0,row1,row2,row3,row4,row5,row6,row7,row8,row9⟩

theorem listNames : ledger.map Entry.term = Numbers.names := by decide +kernel

end Zodiac.Alternatives
