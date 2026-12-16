import Zodiac.Census.Follow

namespace Zodiac.Census

open Rotation Runs Counting Window Inverse Terms Projection Amend Omission
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

def doublePass (pad extend : Bool) (k : Key Char) :=
  dual pad extend k ∧ nearby pad extend (z13.map k)

def doubleNew (pad extend : Bool) (k : Key Char) :=
  dual pad extend k ∧ additional pad extend (z13.map k)

theorem separate (a : nearM pad extend k) (b : nearE pad extend k) : False :=
  (by decide +kernel : 'M' ≠ 'E') (simpleOf a.1.1.1.1.2.1 _ (by decide +kernel) _
    (by decide +kernel) (a.2.1.trans b.2.1.symm))

theorem skipN (a : nearM pad extend k) (n : k 'N' = 'N') : False :=
  (by decide +kernel : '[' ≠ 'N') (simpleOf a.1.1.1.1.2.1 _ (by decide +kernel) _
    (by decide +kernel) (a.2.2.trans n.symm))

theorem withBoth (hit : dual pad extend k) :
    nearby pad extend (z13.map k) ↔
    (nearM pad extend k ∨ nearE pad extend k) ∨ nearEnd pad extend k := by
  obtain ⟨⟨b,d⟩,c,h⟩ := hit
  have spare := tailSpare b (pad := pad) ⟨c,h⟩
  rw [fullRule]
  simp only [changedD,changedC,changedH,nearM,nearE,nearEnd,dual,core,both,lateH]
  grind

theorem countPass : Measured doublePass ⟨96740,19684,175180,26714⟩ := by
  have left := countDuring.add countBefore (fun _ _ _ => separate)
  have right := left.add countEnd (by
    intro p e k l v
    rcases l with h|h
    · exact skipN h v.2.2.1
    have first := h.2.1
    have last := v.2.1
    grind)
  apply right.cast
  intro p e k
  constructor
  · intro h
    have hit : dual p e k := by rcases h with (x|x)|x <;> exact x.1
    exact ⟨hit,(withBoth hit).mpr h⟩
  intro h
  exact (withBoth h.1).mp h.2

theorem newEnd (h : dual pad extend k) (v : finalFive extend k)
    (forced : k 'z' = 'C' → k 'K' = 'S') : doubleNew pad extend k := by
  refine ⟨h,(outcome _ _ _).mpr (.inr ⟨h.1.1,h.1.2,.inr ⟨h.2,v⟩⟩),?_⟩
  intro pass
  rcases (withBoth h).mp pass with (m|e)|l
  · exact skipN m v.2.2.1
  · have a := e.2.1
    have b := v.2.1
    grind
  exact l.2.2.2.2.2.1 (forced l.2.2.2.1)

theorem countNewEnd : Measured doubleNew ⟨1316,112,2356,152⟩ := by
  have raw := countFinalC.add countFinalH (by
    intro p e k x y
    have c := x.2.2.1
    have h := y.2.2
    grind)
  apply raw.cast
  intro p e k
  constructor
  · rintro (⟨h,v,_,s⟩|⟨h,v,z⟩)
    · exact newEnd h v (fun _ => s)
    exact newEnd h v (by grind)
  rintro ⟨h,ok,no⟩
  rcases extraShape _ _ _ ok no with m|⟨_,v,force⟩
  · exact (m.1.2.1 h.2.2).elim
  rcases v.2.2.2.1 with c|z
  · exact .inl ⟨h,v,c,force c⟩
  exact .inr ⟨h,v,z⟩

end Zodiac.Census
