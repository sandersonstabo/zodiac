import Zodiac.Sections.Upper

namespace Zodiac.Sections

open Rotation Runs Window Inverse
open Conjunction (begins target)
open Attestation (utterance lexicon second)
open Outside (beginning ending exact relaxed)
open Unlink (pair joint third fourth links free)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws vs ls rs : List Word}

def witness (x y : Word) :=
  Unlink.test false x y ∧ (x = third ∨ x = fourth) ∧
  ((beginning y ∈ lefts ∧ ending y = "GVORTOO".toList) ∨
    (beginning y ∈ alternates ∧ ending y ∈ otherEnds))

instance (x y : Word) : Decidable (witness x y) := by
  unfold witness
  infer_instance

theorem firstGroup : ∀ e ∈ across third lefts ["GVORTOO".toList], witness e.1 e.2 := by decide +kernel

theorem secondGroup : ∀ e ∈ across third alternates otherEnds, witness e.1 e.2 := by decide +kernel

theorem thirdGroup : ∀ e ∈ across fourth alternates ends, witness e.1 e.2 := by decide +kernel

theorem witnesses (m : (x,y) ∈ observed) : witness x y := by
  rw [observed,List.mem_append,List.mem_append] at m
  rcases m with (m|m)|m
  · exact firstGroup _ m
  · exact secondGroup _ m
  exact thirdGroup _ m

end Zodiac.Sections
