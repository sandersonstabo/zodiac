import Zodiac.LastRow.End

namespace Zodiac.LastRow

open Rotation Grammar
open Inverse (atPos)

set_option maxRecDepth 32768
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 4096

variable {v w x y z t : Word} {a b c d : Char} {k : Key Char} {f g : Bool} {i j n : Nat}

def index (f : Bool) (n : Nat) := if f then 16-n else n

theorem before (hi : i < x.length) : atPos (x ++ y) i = atPos x i := by
  simp only [atPos,List.getD_eq_getElem?_getD,List.getElem?_append_left hi]

theorem after (hi : x.length ≤ i) : atPos (x ++ y) i = atPos y (i-x.length) := by
  simp only [atPos,List.getD_eq_getElem?_getD,List.getElem?_append_right hi]

theorem fromTop (len : w.length = 17) (f : Bool) (small : n < 17) :
    atPos (w ++ suffix) (index f n) = atPos (orient f w) n := by
  have lim : index f n < w.length := by unfold index; split <;> omega
  rw [before lim]
  cases f
  · rfl
  simp only [index,orient,ite_true,atPos,List.getD_eq_getElem?_getD,
    List.getElem?_reverse (show n < w.length from by omega),len]

theorem atTop (hw : w.length = 17)
    (h : Whole.stable (w++suffix) ((tape f g).map k) i) (hn : n < 17)
    (hne : index f n ≠ i) :
    atPos (orient f w) n = atPos ((tape f g).map k) (index f n) :=
  (fromTop hw f hn).symm.trans (h.2 _ hne).symm

theorem low (hw : w.length = 17)
    (h : Whole.stable (w++suffix) ((tape f g).map k) i) (hn : 17 ≤ n) (hne : n ≠ i) :
    atPos ((tape f g).map k) n = atPos suffix (n-17) := by
  rw [h.2 n hne,after (show w.length ≤ n from by omega),hw]

theorem atC (len : w.length = 17)
    (h : Whole.stable (w++suffix) ((tape f g).map k) i) (hne : index f 0 ≠ i) :
    atPos (orient f w) 0 = k 'C' := by
  rw [atTop len h (by decide : 0 < 17) hne]
  cases f <;> cases g <;> rfl

theorem atNine (len : w.length = 17)
    (h : Whole.stable (w++suffix) ((tape f g).map k) i) (hne : index f 1 ≠ i) :
    atPos (orient f w) 1 = k '9' := by
  rw [atTop len h (by decide : 1 < 17) hne]
  cases f <;> cases g <;> rfl

theorem atO (len : w.length = 17)
    (h : Whole.stable (w++suffix) ((tape f g).map k) i) (a : index f 5 ≠ i) (b : index f 13 ≠ i) :
    atPos (orient f w) 5 = atPos (orient f w) 13 := by
  rw [atTop len h (by decide : 5 < 17) a,atTop len h (by decide : 13 < 17) b]
  cases f <;> cases g <;> rfl

theorem forceA (len : w.length = 17)
    (h : Whole.stable (w++suffix) ((tape f true).map k) i) (ok : spins (tape f true) k) : i = 17 := by
  obtain ⟨one,two⟩ := reverseBlock ok
  by_cases e : i = 17
  · exact e
  have p : k '9' = 'A' := by
    have hh := low len h (by decide : 17 ≤ 17) (Ne.symm e)
    cases f <;> exact hh
  by_cases q : i = 26
  · have r : k 'F' = 'A' := by
      have h1 := low len h (by decide : 17 ≤ 29) (by omega)
      cases f <;> exact h1
    exact (two (p.trans r.symm)).elim
  have r : k 'j' = 'A' := by
    have h1 := low len h (by decide : 17 ≤ 26) (Ne.symm q)
    cases f <;> exact h1
  exact (one (p.trans r.symm)).elim

end Zodiac.LastRow
