import Zodiac.Terms.Rails

namespace Zodiac.Terms

open Rotation Runs Counting Window Inverse
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}

open Numbers (names)

theorem fiveOnly (s : simultaneous false extend x y) (h : position y extra 26) :
    extend = false := by
  cases extend
  · rfl
  exact False.elim ((by decide +kernel : 26 ∉ locations true extra) (locate s h))

theorem hasV {l d : String} {b c : Word} (h : spelling extend l d b u c v r t x y) :
    atPos y 5 = 'V' := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,alts⟩ := trioOnly h
  obtain ⟨_,_,_,_,s,p,_,_,_⟩ := h
  obtain ⟨k,w,rfl,f,g⟩ := s
  have len := (markOrder k).1
  rcases alts with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact relative (j := 2) p len (by decide +kernel)
  · exact relative (j := 2) p len (by decide +kernel)
  exact relative (j := 3) p len (by decide +kernel)

theorem forcedLetters : ForcedLetters := by
  intro extend l d b u c v r t x y h
  have a := hasV h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,_⟩ := trioOnly h
  obtain ⟨_,_,_,_,s,_,_,p,q⟩ := h
  obtain ⟨k,w,rfl,f,g⟩ := s
  have len := (markOrder k).1
  have o : k 'C' = 'O' := relative (j := 2) p len (by decide +kernel)
  have i : k 'E' = 'I' := relative (j := 0) q len (by decide +kernel)
  have n : k 'L' = 'N' := relative (j := 1) q len (by decide +kernel)
  have c : k 'z' = 'C' := relative (j := 2) q len (by decide +kernel)
  have e : k 'P' = 'E' := relative (j := 3) q len (by decide +kernel)
  have s : k '9' = 'S' := relative (j := 5) q len (by decide +kernel)
  refine ⟨?_,o,s,a⟩
  obtain ⟨first,second,third,_⟩ := Inverse.starts w
  rw [← w.2.2.2]
  change [k 'A',k 'E',k 'N',k 'z',k '0'] = ['O','I','N','C','E']
  rw [← first,o,i,← second,n,c,← third,e]

def concrete (l : String) (r : Nat) (y : Word) :=
  l ∈ names ∧ "TWO" ∈ names ∧ extra ∈ swaps distance ∧ ordered l.toList angle "TWO".toList extra r 26 ∧
    passes false y 'A' ∧ position y l.toList (r-l.toList.length) ∧ position y angle r ∧
    position y "TWO".toList (26-"TWO".toList.length) ∧ position y extra 26

instance (l : String) (r : Nat) (y : Word) : Decidable (concrete l r y) := by
  unfold concrete position
  infer_instance

theorem attain {l : String} (h : concrete l r y) :
    ∃ x y, spelling false l "TWO" l.toList angle "TWO".toList extra r 26 x y := by
  obtain ⟨a,b,s,ord,p,rest⟩ := h
  refine ⟨inferred y 'A',y,a,b,.inl ⟨rfl,rfl,.inl ⟨rfl,s⟩⟩,ord,?_,rest⟩
  exact (Inverse.decode ..).mpr ⟨_,lift p false false id,rfl⟩

theorem three : Three := by
  intro extend l d b u c v r t
  constructor
  · rintro ⟨x,y,h⟩
    refine ⟨?_,trioOnly h⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,_⟩ := trioOnly h
    exact fiveOnly h.2.2.2.2.1 h.2.2.2.2.2.2.2.2
  rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,alt⟩
  rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact attain (y := "OSOOSVSDOBLFIVERADIANSLTWOINCEHS".toList) (by decide +kernel)
  · exact attain (y := "OSOOSVLDOBLSEVENRADIANSTWOINCEHS".toList) (by decide +kernel)
  exact attain (y := "OSOOSVSDOBELEVENRADIANSTWOINCEHS".toList) (by decide +kernel)

end Zodiac.Terms
