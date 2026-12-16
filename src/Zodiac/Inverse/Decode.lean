import Zodiac.Inverse.Recover

namespace Zodiac.Inverse

open Rotation Runs Counting Window

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {a : Char} {i j n : Nat}

theorem decode : Decode := by
  intro pad extend x y
  constructor
  · rintro ⟨k,w,rfl,f,g⟩
    obtain ⟨u,v,counts⟩ := (fitsBoth w.2.1 pad).mp ⟨f,g⟩
    refine ⟨k 'K',⟨markOrder k,?_,w.1 _ (by decide +kernel),?_,?_,?_,u,v,?_⟩,reconstruct w⟩
    · intro c hc
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hc
      exact w.1 _ (List.mem_append.mpr (.inr hs))
    · rw [keys w signs (by decide +kernel)]
      exact ndMap (by decide +kernel) (fun a ha b hb =>
        w.2.1 a ((signsSeen a).mp ha) b ((signsSeen b).mp hb))
    · exact (starts w).1.symm
    · intro e
      exact ((starts w).2.2.2 e).symm
    rw [keys w distinctSigns (by decide +kernel)]
    exact counts
  rintro ⟨a,⟨h,alpha,yes,nd,e,t,u,v,c⟩,rfl⟩
  have first : holdsStart extend (fromY y a) := ⟨e.symm,rfl,rfl,fun h => (t h).symm⟩
  have emit := original h a
  have s := simpleOf nd
  refine ⟨_,⟨asAlphabet h alpha yes,s,makesRun first,spelled y a⟩,emit,?_⟩
  apply (fitsBoth s pad).mpr
  rw [emit]
  exact ⟨u,v,c⟩

theorem recovery : Recovery := by
  rintro pad extend x y ⟨k,w,rfl,_⟩
  have h := reconstruct w
  cases extend with
  | false => rw [← w.2.2.2] at h ⊢; exact h
  | true =>
    change x = inferred (z32.map k) (k 'W')
    rw [(starts w).2.2.2 rfl]
    exact h

theorem sixUnique {z : Word} (one : simultaneous pad true x y) (two : simultaneous pad true z y) : x = z :=
  (recovery _ _ _ _ one).trans (recovery _ _ _ _ two).symm

theorem fiveUnique {z : Word} (one : simultaneous pad false x y) (two : simultaneous pad false z y) :
    x = z ↔ atPos x 5 = atPos z 5 := by
  refine ⟨by rintro rfl; rfl,?_⟩
  intro same
  have first := recovery _ _ _ _ one
  rw [same] at first
  exact first.trans (recovery _ _ _ _ two).symm

end Zodiac.Inverse
