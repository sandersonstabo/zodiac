import Zodiac.Inverse.Decode

namespace Zodiac.Inverse

open Rotation Runs Counting Window

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {a : Char} {i j n : Nat}

def july := "AGESFEDSALTBEEFUNTILLTHEYAREGORG".toList
def regular := "AGESFEDSALTBEEFUNTILTHEYAREGORGE".toList
def stage := "ANONMANYAVASEANDJARONMANYASCREEN".toList

def loose (extend : Bool) (y : Word) :=
  ∃ k : Key Char, alphabetic k ∧ simple k ∧ run k 0 25 (width extend) ∧ z32.map k = y

def cyclic (y : Word) :=
  ∃ k : Key Char, z32.map k = y ∧
    ∀ b, ∃ w : Word, w.Nodup ∧ Fragment w (project k b z32)

def Passage : Prop :=
  loose false july ∧ loose false stage ∧ ¬ loose true july ∧ ¬ loose true stage ∧
  ¬ copiesAgree regular ∧ ¬ cyclic july ∧ ¬ cyclic stage

theorem possible (h : copiesAgree y) (all : y ⊆ Partial.alphabet)
    (first : atPos y 8 = atPos y 0) (nd : (signs.map (fromY y 'B')).Nodup) :
    loose false y := by
  have start : holdsStart false (fromY y 'B') := ⟨first.symm,rfl,rfl,by simp⟩
  exact ⟨_,asAlphabet h all (by decide +kernel),simpleOf nd,makesRun start,original h 'B'⟩

theorem lastNew (h : loose true y) : atPos y 30 ≠ atPos y 26 ∧ atPos y 30 ≠ atPos y 29 := by
  obtain ⟨k,a,s,r,rfl⟩ := h
  have w := starts (x := z13.map k) (k := k) (extend := true) ⟨a,s,r,rfl⟩
  change k 'W' ≠ k 'E' ∧ k 'W' ≠ k 'P'
  rw [w.2.2.2 rfl,w.2.2.1]
  constructor
  · intro eq
    have := s 'K' (by decide) 'E' (by decide) eq
    contradiction
  intro eq
  have := s 'K' (by decide) '0' (by decide) eq
  contradiction

theorem projectionOf (h : cyclic y) (c : Char) :
    ∃ w : Word, w.Nodup ∧ Fragment w (project (fromY y 'B') c z32) := by
  obtain ⟨k,rfl,all⟩ := h
  have same := List.map_inj_left.mp (original (markOrder k) 'B')
  have proj : project (fromY (z32.map k) 'B') c z32 = project k c z32 := by
    apply List.filter_congr
    intro s m
    simp [same s m]
  rw [proj]
  exact all c

theorem rejectJuly : ¬ cyclic july := by
  intro h
  obtain ⟨w,nd,frag⟩ := projectionOf h 'E'
  let seq := "JO?O%L".toList
  have eq : project (fromY july 'B') 'E' z32 = seq := by decide +kernel
  have few := tripleFree z32 sparseLong (fromY july 'B') 'E'
  rw [eq] at few frag
  have size := toSteps nd frag few 1 3 (by decide) (by decide) (by decide) (by decide +kernel)
  have len : w.length = 2 := by omega
  obtain ⟨q,_,period⟩ := Slots.phaseOf (by omega) frag
  have no : Slots.mark seq 0 ≠ Slots.mark seq 2 := by decide +kernel
  apply no
  rw [period 0 (by decide),period 2 (by decide),Nat.add_zero,← len,Nat.add_mod_right]

theorem rejectStage : ¬ cyclic stage := by
  intro h
  obtain ⟨w,nd,frag⟩ := projectionOf h 'A'
  let seq := "COAfOXjC".toList
  have eq : project (fromY stage 'B') 'A' z32 = seq := by decide +kernel
  have few := tripleFree z32 sparseLong (fromY stage 'B') 'A'
  rw [eq] at few frag
  have a := toSteps nd frag few 0 7 (by decide) (by decide) (by decide) (by decide +kernel)
  have b := toSteps nd frag few 1 4 (by decide) (by decide) (by decide) (by decide +kernel)
  omega

theorem spellings : Passage := by
  have a : copiesAgree july := by unfold copiesAgree; decide +kernel
  have b : copiesAgree stage := by unfold copiesAgree; decide +kernel
  refine ⟨possible a (by decide +kernel) (by decide +kernel) (by decide +kernel),
    possible b (by decide +kernel) (by decide +kernel) (by decide +kernel),
    fun h => (lastNew h).1 (by decide +kernel),fun h => (lastNew h).2 (by decide +kernel),
    ?_,rejectJuly,rejectStage⟩
  unfold copiesAgree
  decide +kernel

end Zodiac.Inverse
