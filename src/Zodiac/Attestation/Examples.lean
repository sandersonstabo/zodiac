import Zodiac.Attestation.Complete

namespace Zodiac.Attestation

open Rotation Runs Window Inverse
open Conjunction (short matchesKey)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws : List Word}

def key (f : Char) : Key Char
  | 'A' => 'O'
  | 'E' => 'U'
  | 'N' => 'T'
  | 'z' => 'W'
  | '0' => 'E'
  | 'K' => 'R'
  | 'M' => 'N'
  | _ => f

theorem satisfies (pad extend : Bool) :
    ∀ d ∈ "FS".toList, matchesKey pad extend none (key d) := by
  unfold matchesKey Conjunction.shape Conjunction.fixedLetters
  cases pad <;> cases extend <;> decide +kernel

theorem admitted (pad extend : Bool) :
    short pad extend none first ∧ short pad extend none second := by
  have g := Conjunction.criterion pad extend none List.mem_cons_self
  have l := satisfies pad extend
  exact ⟨(g _).mpr ⟨key 'F',l 'F' (by decide +kernel),rfl⟩,
         (g _).mpr ⟨key 'S',l 'S' (by decide +kernel),rfl⟩⟩

theorem wordsFound : utterance (text "LEFT".toList) ∧ utterance (text "REST".toList) ∧
    utterance (text "WEST".toList) := by
  unfold utterance
  decide +kernel

theorem realize (pad extend : Bool) (h : (ws,x) ∈ answers) : present pad extend none ws x := by
  simp only [answers,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  obtain ⟨u,v⟩ := admitted pad extend
  obtain ⟨l,r,w⟩ := wordsFound
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨u,l,Forward.preserve (.replace 'N' 'L' "EFTON".toList) "OUTWERE".toList⟩
  · exact ⟨v,r,Forward.preserve (.replace 'N' 'R' "ESTON".toList) "OUTWERE".toList⟩
  · exact ⟨v,w,Forward.preserve (.replace 'N' 'W' "ESTON".toList) "OUTWERE".toList⟩

end Zodiac.Attestation
