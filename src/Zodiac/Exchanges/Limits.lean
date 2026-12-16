import Zodiac.Exchanges.Site

namespace Zodiac.Exchanges

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}
open Alternatives

variable {z : Word} {m : Shape}

theorem fullGap (s : witness k extend x) (f : fits k early)
    (hi : r < 5) : k (atPos z32 r) ≠ k 'O' := by
  have table : ∀ i ∈ List.range 5, (atPos z32 i :: interval 5 13).Sublist distinctSigns := by
    decide +kernel
  have small := (table r (List.mem_range.mpr hi)).map k
  have cap := Nat.le_trans (small.count_le (k 'O')) (payable s f _)
  have cyc := ((fitsIff s.2.1 (monotone (pad:=false)).1.2).mp f).1
  have gap := actualGap cyc (d:=(5,13)) (by decide +kernel)
  change ((interval 5 13).map k).count (k 'O') = early (k 'O') at gap
  intro eq
  simp only [List.map_cons,List.count_cons,eq,BEq.rfl,ite_true,gap] at cap
  omega

theorem freeLetter (mem : m ∈ Alternatives.close) (slot : r ∈ slots m)
    (s : witness k extend x) (f : fits k early) (a : has (z32.map k) m)
    (other : m.2.2.2 ≠ "ONE") : k (atPos z32 r) ≠ partialKey (form m) 'O' := by
  let q := partialKey (form m)
  have table : ∀ t ∈ Alternatives.close, t.2.2.2 ≠ "ONE" →
      let l := partialKey (form t)
      l 'O' ≠ ' ' ∧ (t.2.2.2 = "TWO" ∨ early (l 'O') ≤ (visible l distinctSigns).count (l 'O')) := by
    decide +kernel
  obtain ⟨real,e⟩ := table m mem other
  rcases e with two|filled
  · have hi := (of_decide_eq_true (List.mem_filter.mp slot).2).2.2.2 two
    have fixed := Or.resolve_left (contains s (totalPins s a) 'O') real
    rw [fixed]
    exact fullGap s f hi
  intro eq
  have lt := (spare mem slot s f a).1
  rw [eq] at lt
  exact (Nat.not_lt_of_ge filled) lt

theorem limits : Limits := by
  rintro ext m i c e ⟨d,x,y,z,h,a,b,one,rfl,rfl⟩
  obtain ⟨mem,slot,same⟩ := site d h a b one
  refine ⟨mem,slot,?_,same⟩
  unfold letters
  split
  · rename_i unit
    exact List.mem_singleton.mpr ((replacement _ _ _ _ _ _ d h a b one).2.2.2.2 unit).1
  rename_i other
  have diff := one.2.1
  rw [same] at diff
  obtain ⟨⟨k,s,rfl,f⟩,_⟩ := h
  rw [onBoard one.1] at diff ⊢
  obtain ⟨left,az⟩ := spare mem slot s f a
  exact List.mem_filter.mpr ⟨az,decide_eq_true ⟨diff,freeLetter mem slot s f a other,left⟩⟩

end Zodiac.Exchanges
