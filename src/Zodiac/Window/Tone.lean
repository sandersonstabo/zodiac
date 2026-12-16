import Zodiac.Window.Separate

namespace Zodiac.Window

open Rotation Runs Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {x v : Word}

inductive Tone
  | last
  | both
  | single
  | other
  deriving DecidableEq, Repr

abbrev Tones := List Tone

def tint (pad : Bool) (a : Char) : Tone :=
  if a ∈ long then .last else if a ∈ multiple then .both else
    if a ∈ lone pad then .single else .other

def pool (pad : Bool) (t : Tone) :=
  (useBoth pad).filter fun a => tint pad a == t

def stock (pad : Bool) : Tone → Nat
  | .last => 3
  | .both => 7
  | .single => if pad then 9 else 4
  | .other => 7

def toneWord (pad : Bool) (s : Tones) (v : Word) :=
  v.Nodup ∧ v ⊆ useBoth pad ∧ v.map (tint pad) = s

variable {s : Tones} {t : Tone} {a : Char}

theorem supply (pad : Bool) (t : Tone) :
    Size (fun a => a ∈ useBoth pad ∧ tint pad a = t) (stock pad t) := by
  refine ⟨pool pad t,?_,?_,fun a => by simp [pool]⟩
  · exact List.filter_sublist.nodup (by cases pad <;> decide +kernel)
  cases pad <;> cases t <;> decide +kernel

theorem singleMem (pad : Bool) (a : Char) :
    a ∈ lone pad ↔ a ∈ useBoth pad ∧ tint pad a = .single := by
  have h : ∀ a ∈ lone pad, a ∈ useBoth pad ∧ tint pad a = .single := by
    cases pad <;> decide +kernel
  refine ⟨h a,fun ⟨_,ha⟩ => ?_⟩
  unfold tint at ha
  grind

theorem longMem (pad : Bool) (a : Char) :
    a ∈ long ↔ a ∈ useBoth pad ∧ tint pad a = .last := by
  have h : ∀ a ∈ long, a ∈ useBoth pad ∧ tint pad a = .last := by
    cases pad <;> decide +kernel
  refine ⟨h a,fun ⟨_,ha⟩ => ?_⟩
  unfold tint at ha
  split at ha <;> grind

theorem multiMem (pad : Bool) (a : Char) :
    a ∈ multiple ↔ tint pad a ∈ [.last,.both] := by
  have h : long ⊆ multiple := by decide +kernel
  simp only [tint,List.mem_cons,List.not_mem_nil,or_false]
  have : a ∈ long → a ∈ multiple := fun ha => h ha
  grind

theorem usedSize (t : Tone) (pad : Bool) (v : Word) (nd : v.Nodup) :
    Size (fun a => a ∈ v ∧ tint pad a = t) ((v.map (tint pad)).count t) := by
  refine ⟨v.filter (fun a => tint pad a == t), List.filter_sublist.nodup nd,?_,
    fun a => by simp⟩
  rw [List.count_eq_length_filter, List.filter_map]
  simp [Function.comp_def]

theorem leftSize (t : Tone) (nd : v.Nodup) (sub : v ⊆ useBoth pad) :
    Size (fun a => a ∈ useBoth pad ∧ tint pad a = t ∧ a ∉ v)
      (stock pad t - (v.map (tint pad)).count t) := by
  have h := (supply pad t).diff (usedSize t pad v nd) (fun a ha => ⟨sub ha.1,ha.2⟩)
  exact h.transport fun a => by grind

end Zodiac.Window
