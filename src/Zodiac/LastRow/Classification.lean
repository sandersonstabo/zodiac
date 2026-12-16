import Zodiac.LastRow.Choice

namespace Zodiac.LastRow

open Rotation Grammar
open Inverse (atPos)

set_option maxRecDepth 32768
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 4096

variable {v w x y z t : Word} {a b c d : Char} {k : Key Char} {f g : Bool} {i j n : Nat}

def readBack (w : Word) : Key Char :=
  fun c => (((tape false true).zip (w ++ suffix)).lookup c).getD ' '

theorem examples : Examples := by
  refine ⟨⟨by decide,false,"HALFARADIAN".toList,?_,[],?_,"ZEROIN".toList,?_,by decide⟩,
    ⟨by decide,false,"HALFRADIAN".toList,?_,"AND".toList,?_,"ANIN".toList,?_,by decide⟩,
    ⟨readBack zero,?_⟩,⟨readBack half,?_⟩⟩ <;> decide +kernel

theorem soFar (h : (tape f g).map k = w ++ suffix) :
    Whole.stable (w++suffix) ((tape f g).map k) 32 := by
  rw [h]
  exact ⟨rfl,fun _ _ => rfl⟩

theorem classification : Classification := by
  intro t source f g
  constructor
  · rintro ⟨l,h⟩
    obtain rfl := mustReverse source (soFar h)
    obtain ⟨rfl,q⟩ := classificationStep source (soFar h) (.inr rfl)
    exact ⟨rfl,rfl,q⟩
  rintro ⟨rfl,rfl,rfl|rfl⟩
  · exact examples.2.2.1
  exact examples.2.2.2

theorem pins : Pins := by
  intro u hw p q g h
  obtain ⟨rfl,rfl,r⟩ := (classification u hw p q).mp ⟨g,h⟩
  have pos (n : Nat) := congrArg (fun v : Word => atPos v n) h
  rcases r with rfl|rfl
  · exact Or.inl ⟨rfl,pos 8,pos 22,pos 20,pos 9,pos 7⟩
  exact Or.inr ⟨rfl,pos 8,pos 22,pos 20,pos 9,pos 7⟩

end Zodiac.LastRow
