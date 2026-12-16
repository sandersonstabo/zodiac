import Zodiac.Sections.Opening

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

theorem noSpare (f : Frame pad v x k) (c : k 'C' = 'O') : k 'P' ≠ 'O' ∧ k 'W' ≠ 'O' := by
  have g := Outside.count (cycles f).1 (show atPos (z32.map k) 0 = 'O' from c) f.key.2.2.2.2.2
  have shift : (beginning (z32.map k)).Perm
      ("C9J|#k".toList.map k ++ [k 'O',k '[']) := by
    have p : (z32.take 8).Perm ("C9J|#k".toList ++ ['O','[']) := by decide +kernel
    rw [beginning,← List.map_take]
    exact (p.map k).trans (by rw [List.map_append]; exact List.Perm.refl _)
  rw [shift.count_eq 'O',List.count_append,center f] at g
  have fs' := fs f
  have er : ['C',k '['].count 'O' = 0 := by
    have n : ∀ l ∈ "FS".toList, ['C',l].count 'O' = 0 := by decide +kernel
    exact n _ fs'
  rw [er,Nat.add_zero] at g
  have u := budget f 'O'
  change (("C9J|#k".toList ++ ['L','P','W']).map k).count 'O' + _ + _ ≤ _ at u
  rw [List.map_append,List.count_append,g,
    show (target none).count 'O' = 1 by decide +kernel,show sharedSize pad 'O' = 4 by cases pad <;> decide +kernel] at u
  have z : [k 'L',k 'P',k 'W'].count 'O' = 0 := by
    change 3 + [k 'L',k 'P',k 'W'].count 'O' + _ + _ ≤ _ at u
    omega
  have e := List.count_eq_zero.mp z
  exact ⟨fun t => e (.tail _ (t ▸ List.mem_cons_self)),fun t => e (.tail _ (.tail _ (t ▸ List.mem_cons_self)))⟩

def lastTest (w : Word) := atPos w 4 ≠ 'O' ∧ atPos w 5 ≠ 'O'

theorem finishU : ∀ t ∈ parse (right ['O'] loop 'U' 'W'), lastTest t.flatten →
    atPos t.flatten 6 = 'L' ∨ t.flatten = "OUTWEEK".toList := by
  unfold lastTest
  decide +kernel

theorem finishV : ∀ t ∈ parse (right ['O'] "OK".toList 'V' 'R'), lastTest t.flatten →
    t.flatten ∈ otherEnds ∧ atPos t.flatten 6 = 'O' ∧ 1 < (t.filter Attestation.little).length := by
  unfold lastTest
  decide +kernel

end Zodiac.Sections
