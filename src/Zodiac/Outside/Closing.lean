import Zodiac.Outside.Shape

namespace Zodiac.Outside

open Rotation Runs Window Inverse
open Conjunction (begins target)
open Attestation (present lexicon first second)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws vs ls rs : List Word}

theorem openMask (h : fits pad extend form ws x y) (g : a = ' ' ∨ a = atPos y 1) :
    Fills (start a (atPos y 7)) (beginning y) := by
  obtain ⟨_,s,c,_,_,_⟩ := shapes _ _ _ _ _ _ h
  obtain ⟨k,_,rfl,_⟩ := h.2.2.1
  have q : a = ' ' ∨ a = k '9' := g
  change Fills (start a (k '[')) [k 'C',k '9',k 'J',k '|',k '#',k 'O',k 'k',k '[']
  exact .cons (.inr s.symm) (.cons q (.cons (.inl rfl) (.cons (.inl rfl) (.cons (.inl rfl)
    (.cons (.inr c.symm) (.cons (.inl rfl) (.cons (.inr rfl) .nil)))))))

theorem opening : Opening := by
  intro pad extend form ws x y h e
  obtain ⟨count,_,_,f,_⟩ := shapes _ _ _ _ _ _ h
  exact empty _ f _ (exactParse (openMask h (.inl rfl)) e) count

theorem endMask (h : fits pad extend form ws x y) : Fills finish (ending y) := by
  obtain ⟨_,_,_,_,_,s⟩ := shapes _ _ _ _ _ _ h
  obtain ⟨k,_,rfl,_⟩ := h.2.2.1
  change [k 'C',k 'E',k 'L',k 'z',k 'P'] = ['O','U','T','W','E'] at s
  simp only [List.cons.injEq] at s
  change Fills finish [k 'C',k 'E',k 'L',k 'z',k 'P',k 'W',k '9']
  rw [s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1]
  exact .cons (.inr rfl) (.cons (.inr rfl) (.cons (.inr rfl) (.cons (.inr rfl)
    (.cons (.inr rfl) (.cons (.inl rfl) (.cons (.inl rfl) .nil))))))

def allowedEnd (pad extend : Bool) (v : Word) :=
  (extend = true → atPos v 5 = 'R') ∧ small pad (atPos v 6) = large pad (atPos v 6)

theorem forcesEnd (h : fits pad extend form ws x y) : allowedEnd pad extend (ending y) := by
  obtain ⟨_,f⟩ := forces h
  obtain ⟨a,g,_⟩ := (Inverse.decode ..).mp h.2.2.1
  obtain ⟨u,v,_⟩ := g.2.2.2.2.2.2
  have m : (1,31) ∈ pairs := by decide +kernel
  have eq : small pad (atPos y 1) = large pad (atPos y 1) := Nat.add_left_cancel ((u _ m).trans (v _ m).symm)
  obtain ⟨k,hw,rfl,_⟩ := h.2.2.1
  refine ⟨?_,eq⟩
  intro e
  rw [(copied hw).2 e]
  rcases f with rfl|rfl <;> rfl

theorem remaining (pad extend : Bool) :
    ∀ v ∈ endings, allowedEnd pad extend v →
    extend = false ∧ (v = "OUTWELL".toList ∨ pad = true ∧ v = "OUTWEEK".toList) := by
  unfold allowedEnd
  cases pad <;> cases extend <;> decide +kernel

theorem closing : Closing := by
  intro pad extend form ws x y h e
  have r := exactParse (endMask h) e
  rw [possibilities] at r
  exact remaining pad extend _ r (forcesEnd h)

theorem lastCopy (h : fits pad extend form ws x y) :
    atPos y 1 = atPos (ending y) 6 := by
  obtain ⟨_,_,rfl,_⟩ := h.2.2.1
  rfl

end Zodiac.Outside
