import Zodiac.Sections.Budget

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

theorem recognized (f : Frame pad v x k) : x = Attestation.first ∨ x = second ∨ x = third ∨ x = fourth := by
  simpa only [shortSet,List.mem_cons,List.not_mem_nil,or_false] using f.short

theorem observedK (f : Frame pad v x k) (h : 'K' ∈ z32.map k) : pad = true := by
  obtain ⟨c,m,g⟩ := List.mem_map.mp h
  have b := Window.available f.key.2.2.2.2.1 c (List.mem_append_right z13 m)
  rw [g] at b
  cases pad
  · exact (show ¬0 < large false 'K' by decide +kernel) b |>.elim
  rfl

theorem firstG (f : Frame pad v x k) (c : k 'C' = 'G') : x ≠ fourth := by
  intro e
  have m : 'G' ∈ spare.map k := List.mem_map.mpr ⟨'C',by decide +kernel,c⟩
  have h := budget f 'G'
  rw [charge f,e,show (extra fourth).count 'G' = 1 by decide +kernel,
    show sharedSize pad 'G' = 1 by cases pad <;> decide +kernel] at h
  have t := List.count_pos_iff.mpr m
  omega

theorem center (f : Frame pad v x k) : k 'O' = 'C' := by
  have p : Terms.position (z32.map k) (target none) 8 := f.key.2.2.2.2.2
  exact Terms.relative p (by rw [List.length_map]; rfl) (j:=5) (by decide +kernel)

theorem fs (f : Frame pad v x k) : k '[' ∈ "FS".toList := by
  have h : k '[' = atPos x 9 := congrArg (fun r => atPos r 9) f.text
  rw [h]
  rcases recognized f with rfl|rfl|rfl|rfl <;> decide +kernel

theorem openFill (f : Frame pad v x k) (a : k 'C' ∈ u) (b : k '9' ∈ w) (c : k '[' ∈ z) :
    Matches (left u w z) (beginning (z32.map k)) := by
  have g := spaces f
  change [k 'C',k '9',k 'J',k '|',k '#',k 'k',k 'L',k 'P',k 'W'] ⊆ pool at g
  simp only [List.cons_subset,List.nil_subset,and_true] at g
  obtain ⟨_,_,j,p,h,t,_⟩ := g
  change Matches (left u w z) [k 'C',k '9',k 'J',k '|',k '#',k 'O',k 'k',k '[']
  exact .cons (.inr a) (.cons (.inr b) (.cons (.inr j) (.cons (.inr p) (.cons (.inr h)
    (.cons (.inr (List.mem_singleton.mpr (center f))) (.cons (.inr t) (.cons (.inr c) .nil)))))))

theorem endFill (f : Frame pad v x k) (p : k 'C' ∈ u) (q : k '9' ∈ w)
    (one : k 'E' = a) (two : k 'z' = b) : Matches (right u w a b) (ending (z32.map k)) := by
  have g := spaces f
  change [k 'C',k '9',k 'J',k '|',k '#',k 'k',k 'L',k 'P',k 'W'] ⊆ pool at g
  simp only [List.cons_subset,List.nil_subset,and_true] at g
  obtain ⟨_,_,_,_,_,_,l,t,z⟩ := g
  change Matches (right u w a b) [k 'C',k 'E',k 'L',k 'z',k 'P',k 'W',k '9']
  exact .cons (.inr p) (.cons (.inr (List.mem_singleton.mpr one)) (.cons (.inr l)
    (.cons (.inr (List.mem_singleton.mpr two)) (.cons (.inr t) (.cons (.inr z) (.cons (.inr q) .nil))))))

theorem types (f : Frame pad v x k) :
    ((x = Attestation.first ∨ x = second) ∧ k 'E' = 'U' ∧ k 'z' = 'W') ∨
    ((x = third ∨ x = fourth) ∧ k 'E' = 'V' ∧ k 'z' = 'R' ∧ k '[' = 'S') := by
  have s : k 'E' = atPos x 1 := congrArg (fun r => atPos r 1) f.text
  have t : k 'z' = atPos x 3 := congrArg (fun r => atPos r 3) f.text
  have r : k '[' = atPos x 9 := congrArg (fun r => atPos r 9) f.text
  rw [s,t,r]
  rcases recognized f with rfl|rfl|rfl|rfl <;> decide +kernel

end Zodiac.Sections
