import Zodiac.Unlink.Ends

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

open Outside (beginning ending exact Fills start)

theorem necessary (h : joint pad v form ws x y) :
    form = none ∧ (x = Attestation.first ∨ x = second ∨ (free v ∧ (x = third ∨ x = fourth))) :=
  (only _ _ _ h.1 _).mp ⟨_,h.2.1⟩

theorem textForm (h : joint pad v form ws x y) :
    (x.take 4 = "OUTW".toList ∧ atPos x 1 = 'U' ∧ atPos x 3 = 'W') ∨
    (x.take 4 = "OVER".toList ∧ atPos x 1 = 'V' ∧ atPos x 3 = 'R') := by
  rcases (necessary h).2 with rfl|rfl|⟨_,rfl|rfl⟩ <;> decide +kernel

theorem initial (h : joint pad v form ws x y) (e : exact (ending y)) : (ending y).take 4 = x.take 4 := by
  have g := textForm h
  obtain ⟨rfl,_⟩ := necessary h
  obtain ⟨k,t,rfl,rfl⟩ := h.2.2
  have p := Outside.exactParse (endWords k) e
  have c := sameSize t
  rcases g with ⟨a,b,d⟩|⟨a,b,d⟩
  · change k 'E' = 'U' at b
    change k 'z' = 'W' at d
    rw [b,d] at p
    exact (startsU _ p c (excludesN t)).trans a.symm
  change k 'E' = 'V' at b
  change k 'z' = 'R' at d
  rw [b,d] at p
  exact (startsV _ p c).trans a.symm

theorem forced : Forced := by
  intro pad v form ws x y h e
  have g := initial h e
  obtain ⟨rfl,_⟩ := necessary h
  obtain ⟨k,f,rfl,rfl⟩ := h.2.2
  have a := (fixed f (.head _)).1
  have c : k 'C' = k 'A' := congrArg (fun q => atPos q 0) g
  have left := ((fitsBoth f.2.1 pad).mp ⟨f.2.2.2.1,f.2.2.2.2.1⟩).1
  exact ⟨g,c.trans a,Outside.count left (c.trans a) f.2.2.2.2.2⟩

theorem incompatible : Incompatible := by
  rintro pad v form ws x y h ⟨l,r⟩
  obtain ⟨_,o,n⟩ := forced _ _ _ _ _ _ h r
  obtain ⟨rfl,f⟩ := necessary h
  have last : atPos x 9 ∈ "FS".toList := by
    rcases f with rfl|rfl|⟨_,rfl|rfl⟩ <;> decide +kernel
  obtain ⟨k,g,rfl,rfl⟩ := h.2.2
  have p : Terms.position (z32.map k) (target none) 8 := g.2.2.2.2.2
  have c : atPos (z32.map k) 5 = 'C' := Terms.relative p (by rw [List.length_map]; rfl)
    (j:=5) (by decide +kernel)
  have fill : Fills (start ' ' (k '[')) [k 'C',k '9',k 'J',k '|',k '#',k 'O',k 'k',k '['] :=
    .cons (.inr o.symm) (.cons (.inl rfl) (.cons (.inl rfl) (.cons (.inl rfl) (.cons (.inl rfl)
      (.cons (.inr c.symm) (.cons (.inl rfl) (.cons (.inr rfl) .nil)))))))
  exact Outside.empty (k '[') last _ (Outside.exactParse fill l) n

end Zodiac.Unlink
