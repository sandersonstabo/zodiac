import Zodiac.LastRow.Borders

namespace Zodiac.LastRow

open Rotation Grammar
open Inverse (atPos)

set_option maxRecDepth 32768
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 4096

variable {v w x y z t : Word} {a b c d : Char} {k : Key Char} {f g : Bool} {i j n : Nat}

def begins (f d : Bool) := (faced f d).filter (fun u => atPos u 0 == 'H')

def fitsLength (len : Nat) (f d : Bool) :=
  (faced f (!d)).filter (fun v => len+v.length == 17)

def entries (f d : Bool) :=
  (begins f d).flatMap fun u => (middle.map (orient f)).flatMap fun s =>
    let first := u++s
    (fitsLength first.length f d).map (first++·)

theorem joined (h : source w) (c : atPos (orient f w) 0 = 'H') : ∃ d, orient f w ∈ entries f d := by
  obtain ⟨d,a,m,s,t,b,l,eq⟩ := facing h f
  have start : a ∈ begins f d := List.mem_filter.mpr ⟨m,beq_iff_eq.mpr ((align m eq).1.symm.trans c)⟩
  have len : (orient f w).length = 17 := by cases f <;> simp [orient,h.1]
  rw [eq,List.length_append] at len
  have endm : b ∈ fitsLength (a++s).length f d :=
    List.mem_filter.mpr ⟨l,beq_iff_eq.mpr len⟩
  exact ⟨d,List.mem_flatMap.mpr ⟨a,start,List.mem_flatMap.mpr ⟨s,t,List.mem_map.mpr ⟨b,endm,eq.symm⟩⟩⟩⟩

def restates (v : Word) := atPos v 5 == atPos v 13

def onlyTwo (f : Bool) (u : Word) := !f && (u == zero || u == half)

theorem compatible : ∀ f d : Bool, ∀ u ∈ entries f d, restates u = true → onlyTwo f u = true := by
  intro a b
  cases a <;> cases b <;> decide +kernel

theorem letterH (hw : source w) (c : atPos (orient f w) 0 = 'H')
    (o : atPos (orient f w) 5 = atPos (orient f w) 13) : f = false ∧ (w = zero ∨ w = half) := by
  obtain ⟨d,m⟩ := joined hw c
  have h := compatible f d _ m (by simp [restates,o])
  cases f
  · simpa [orient,onlyTwo] using h
  simp [onlyTwo] at h

theorem firstIsH (hw : source w)
    (h : Whole.stable (w++suffix) ((tape f true).map k) i) (e : i = 17 ∨ i = 32) :
    atPos (orient f w) 0 = 'H' := by
  rw [atC hw.1 h (by cases f <;> simp [index] <;> omega)]
  have t := low hw.1 h (by decide : 17 ≤ 23) (by omega)
  cases f <;> exact t

theorem classificationStep (hw : source w)
    (h : Whole.stable (w++suffix) ((tape f true).map k) i) (e : i = 17 ∨ i = 32) :
    f = false ∧ (w = zero ∨ w = half) :=
  letterH hw (firstIsH hw h e) (atO hw.1 h (by cases f <;> simp [index] <;> omega)
    (by cases f <;> simp [index] <;> omega))

theorem relaxed : Relaxed := by
  rintro u hw a b g ⟨j,h⟩ ok
  obtain rfl := mustReverse hw h
  have e := forceA hw.1 h ok
  obtain ⟨rfl,_⟩ := classificationStep hw h (.inl e)
  have n := (borders hw false).2.2 rfl (firstIsH hw h (.inl e))
  rw [atNine hw.1 h (by simp [index]; omega)] at n
  have m : g 'j' = 'A' := low hw.1 h (by decide : 17 ≤ 26) (by omega)
  exact (reverseBlock ok).1 (n.trans m.symm)

end Zodiac.LastRow
