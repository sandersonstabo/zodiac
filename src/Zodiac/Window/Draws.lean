import Zodiac.Window.Combine

namespace Zodiac.Window

open Rotation Runs Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {x v : Word}

def joinedReading (pad : Bool) (v : Word) (t : Word × Char × Char) :=
  ∃ p : Char × Char, permitted pad v p.1 p.2 ∧ (literal v,p) = t

theorem valueCorrect (s : Tones) (v : Word) (b : basic pad extend v) (h : toneWord pad s v) :
    Size (joinedReading pad v) (loneValue pad s) := by
  have first : ∃ a, v.take 1 = [a] := by
    apply List.length_eq_one_iff.mp
    simp [b.1]
  obtain ⟨a,first⟩ := first
  unfold loneValue
  split
  · rename_i l
    have each := pairChoices h first ((hasHead h).mpr l)
    exact each.image (fun p => (literal v,p))
      (fun p _ q _ eq => (Prod.mk.inj eq).2)
  rename_i l
  apply Size.empty
  rintro t ⟨p,hp,_⟩
  exact l ((hasHead h).mp hp.1)

theorem drawsTotal (pad extend : Bool) : Size (draws pad extend) (total pad extend (loneValue pad)) := by
  have all := alternatives pad extend (joinedReading pad) (loneValue pad) valueCorrect (by
    rintro a ha b hb t ⟨p,_,rfl⟩ ⟨q,_,eq⟩
    exact uniqueLabel ha.1 hb.1 (Prod.mk.inj eq.symm).1)
  apply all.transport
  intro t
  constructor
  · rintro ⟨a,ha,⟨o,n⟩,h,rfl⟩
    exact (drawnIff ha.1).mpr ⟨ha,h⟩
  rcases t with ⟨x,o,n⟩
  intro h
  have viable : fixed pad extend x := by
    obtain ⟨k,w,p,q,_⟩ := h
    exact ⟨k,w,p,q⟩
  obtain ⟨v,b,rfl⟩ := fromFixed viable
  exact ⟨v,b,(o,n),((drawnIff b.1).mp h).2,rfl⟩

end Zodiac.Window
