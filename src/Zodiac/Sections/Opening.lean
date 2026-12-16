import Zodiac.Sections.Letters
import Zodiac.Sections.Verified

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

def prefixTest (pad : Bool) (w : Word) :=
  let c := atPos w 0
  (w ++ target none).count c = small pad c

theorem seven (pad : Bool) : ∀ ws ∈ parse exactLeft, prefixTest pad ws.flatten →
    atPos ws.flatten 0 = 'G' ∧ atPos ws.flatten 1 = 'O' ∧
    (atPos ws.flatten 7 = 'S' → ws.flatten = block ∨ ws.flatten ∈ lefts) := by
  unfold prefixTest
  cases pad <;> decide +kernel

theorem balance (f : Frame pad v x k) : prefixTest pad (beginning (z32.map k)) := by
  have h := (cycles f).1 (0,25) (by decide +kernel)
  change ((z32.map k).take 0).count (k 'C') + small pad (k 'C') =
    ((z32.map k).take (8+17)).count (k 'C') at h
  have len : ((z32.map k).drop 8).take 17 = target none := f.key.2.2.2.2.2.2
  rw [List.take_zero,List.count_nil,Nat.zero_add,List.take_add,len] at h
  exact h.symm

theorem enough (f : Frame pad v x k) (c : k 'C' = 'G') (g : k '9' = 'O') :
    (beginning (z32.map k)).count 'O' + (ending (z32.map k)).count 'O' = 4 := by
  have h := (cycles f).1 (1,31) (by decide +kernel)
  change ((z32.map k).take 1).count (k '9') + small pad (k '9') =
    ((z32.map k).take 31).count (k '9') at h
  rw [g,show small pad 'O' = 4 by cases pad <;> decide +kernel] at h
  have a : z32.map k = beginning (z32.map k) ++ target none ++ ending (z32.map k) := by
    rw [← shown f]
    rfl
  have b : z32.map k = (z32.map k).take 31 ++ [k '9'] := rfl
  have t := congrArg (fun w => List.count 'O' w) (a.symm.trans b)
  simp only [List.count_append,g] at t
  rw [show (target none).count 'O' = 1 by decide +kernel,show ['O'].count 'O' = 1 by decide +kernel] at t
  change [k 'C'].count 'O' + 4 = _ at h
  rw [c,show ['G'].count 'O' = 0 by decide +kernel] at h
  omega

theorem precise (f : Frame pad v x k) (l : exact (beginning (z32.map k))) (r : relaxed (ending (z32.map k))) :
    x = third ∧ k 'C' = 'G' ∧ k '9' = 'O' ∧
    (beginning (z32.map k) = block ∨ beginning (z32.map k) ∈ lefts) ∧
    Matches withV (ending (z32.map k)) := by
  have t := loops f
  obtain ⟨ws,m,e⟩ := words (openFill f t.1 t.2 (fs f)) l
  have p := seven pad _ m
  rw [e] at p
  obtain ⟨c,b,g⟩ := p (balance f)
  have c' : k 'C' ∈ ['G'] := List.mem_singleton.mpr c
  have b' : k '9' ∈ ['O'] := List.mem_singleton.mpr b
  rcases types f with ⟨_,u,w⟩|⟨a,v,z,s⟩
  · exact (noU (endFill f c' b' u w) r).elim
  exact ⟨a.resolve_right (firstG f c),c,b,g s,endFill f c' b' v z⟩

end Zodiac.Sections
