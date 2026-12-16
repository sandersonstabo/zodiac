import Zodiac.Unlink.Bounds
import Zodiac.Attestation.Classification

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

def decode (x y : Word) : Key Char := fun s =>
  if s ∈ z13 then atPos x (z13.idxOf s) else atPos y (z32.idxOf s)

def test (pad : Bool) (x y : Word) :=
  let k := decode x y
  alphabetic k ∧ (signs.map k).Nodup ∧ z13.map k = x ∧ z32.map k = y ∧
  cycles (small pad) y ∧ cycles (large pad) y ∧
  (∀ b ∈ (distinctSigns.map k).eraseDups, (distinctSigns.map k).count b ≤ sharedSize pad b) ∧
  Terms.position y (target none) (begins none)

instance (pad : Bool) (x y : Word) : Decidable (test pad x y) := by
  unfold test alphabetic cycles Terms.position
  infer_instance

theorem fromTest (t : test pad x y) (e : links v (decode x y)) :
    pair pad v none (decode x y) ∧ z13.map (decode x y) = x ∧ z32.map (decode x y) = y := by
  obtain ⟨a,nd,ux,uy,c,d,b,p⟩ := t
  have s := simpleOf nd
  have h : fits (decode x y) (small pad) ∧ fits (decode x y) (large pad) := by
    rw [fitsBoth s pad,uy]
    refine ⟨c,d,?_⟩
    intro l
    by_cases m : l ∈ distinctSigns.map (decode x y)
    · exact b _ (List.mem_eraseDups.mpr m)
    rw [List.count_eq_zero_of_not_mem m]
    exact Nat.zero_le _
  exact ⟨⟨a,s,e,h.1,h.2,by rw [uy]; exact p⟩,ux,uy⟩

def alternative := "OGOOBCESONEINCHANDARADIANOVERTEG".toList
def other := "OMOOBCESONEINCHANDARADIANOVERTEM".toList

theorem certificates (pad : Bool) : test pad third alternative ∧ test pad fourth other := by
  cases pad <;> decide +kernel

theorem early : utterance (words 'F') ∧ utterance (words 'G') := by
  unfold utterance
  decide +kernel

theorem newCases (pad : Bool) (f : free v) (t : (ws,x) ∈ more) : reading pad v none ws x := by
  obtain ⟨one,two⟩ := certificates pad
  obtain ⟨u,w⟩ := early
  simp only [more,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at t
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h := fromTest (v := v) one ⟨fun _ => rfl,fun _ => rfl,fun m => (f.1 m).elim,fun m => (f.2 m).elim⟩
    exact ⟨⟨_,h.1,h.2.1⟩,u,Forward.preserve (.omit 'U' "FUNUSEON".toList) "OVER".toList⟩
  have h := fromTest (v := v) two ⟨fun _ => rfl,fun _ => rfl,fun m => (f.1 m).elim,fun m => (f.2 m).elim⟩
  exact ⟨⟨_,h.1,h.2.1⟩,w,Forward.preserve (.omit 'U' "GUNUSEON".toList) "OVER".toList⟩

theorem oldCases (pad : Bool) (v : Word) (t : (ws,x) ∈ Attestation.answers) : reading pad v none ws x := by
  obtain ⟨⟨y,⟨k,hw,rfl,u,w⟩,p⟩,sup,near⟩ := Attestation.realize pad true t
  obtain ⟨a,b,c,d⟩ := Inverse.starts hw
  have l : links v k := ⟨fun _ => a,fun _ => b,fun _ => c,fun _ => d rfl⟩
  exact ⟨⟨k,⟨hw.1,hw.2.1,l,u,w,p⟩,hw.2.2.2⟩,sup,near⟩

end Zodiac.Unlink
