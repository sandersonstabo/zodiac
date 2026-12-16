import Zodiac.Sections.Evidence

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

def lastWords := ["ES","IS","PS"].map String.toList

theorem openLeft (m : w ∈ lefts) : exact w := by
  have p : ∀ s ∈ lefts, ∃ t ∈ lastWords,
      ["GO".toList,"I".toList,"ETC".toList,t] ⊆ lexicon ∧ "GOIETC".toList ++ t = s := by decide +kernel
  obtain ⟨t,_,g,rfl⟩ := p _ m
  exact ⟨_,g,by simp⟩

theorem openRight (m : w ∈ alternates) : relaxed w := by
  have p : ∀ s ∈ alternates, ∃ t ∈ lastWords,
      ["TOO".toList,"ETC".toList,t] ⊆ lexicon ∧ "OOOETC".toList ++ t = s := by decide +kernel
  obtain ⟨t,_,g,rfl⟩ := p _ m
  refine ⟨_,g,?_⟩
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
  exact .replace 'O' 'T' ("OOETC".toList ++ t)

theorem closedLeft : relaxed "GVORTOO".toList :=
  ⟨["GO".toList,"OR".toList,"TOO".toList],by decide +kernel,
    .keep 'G' (.replace 'V' 'O' "ORTOO".toList)⟩

theorem closedRight (m : w ∈ otherEnds) : exact w := by
  have p : ∀ s ∈ otherEnds, ∃ t ∈ ["GO","SO","TO"].map String.toList,
      ["OVER".toList,"I".toList,t] ⊆ lexicon ∧ "OVERI".toList ++ t = s := by decide +kernel
  obtain ⟨t,_,g,rfl⟩ := p _ m
  exact ⟨_,g,by simp⟩

end Zodiac.Sections
