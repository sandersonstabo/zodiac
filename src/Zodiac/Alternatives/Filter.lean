import Zodiac.Alternatives.Room

namespace Zodiac.Alternatives

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

def blockedSigns := "C9J|#RTGX6FDVj%HELzPW".toList

def restricted (l : Key Char) :=
  l 'O' ≠ ' ' → ∀ s ∈ blockedSigns, l s ≠ l 'O'

def filterPins (t : Pins) :=
  let l := partialKey t
  consistent (consult t) t ∧ (visible l signs).Nodup ∧
  restricted l ∧ room l ∧
  (∀ d ∈ pairs, deficit late l d ∧ deficit early l d) ∧
  budget (sharedSize false) l

instance (l : Key Char) : Decidable (restricted l) := by
  unfold restricted
  infer_instance

instance (t : Pins) : Decidable (filterPins t) := by
  unfold filterPins consistent
  infer_instance

theorem outside (sub : includes l k) (w : witness k extend x) (f : fits k late) :
    restricted l := by
  have all : ∀ s ∈ blockedSigns, s ∈ z13 ++ z32 ∧ Runs.blocked 'O' s := by decide +kernel
  intro ne s m eq
  have sep := longSeparation (asReduced w.2.1 f) (all s m).1 (all s m).2
  have a := Or.resolve_left (sub _) ne
  have b := Or.resolve_left (sub s) (by rw [eq]; exact ne)
  exact sep (a.symm.trans (eq.symm.trans b))

theorem permits {t : Pins}
    (f : witness k extend x) (e : fits k early) (a : consistent k t)
    (g : witness l extend x) (h : fits l late) (b : consistent l t) :
    filterPins t := by
  have i := contains f a
  have j := contains g b
  have earlyMax : ∀ c, early c ≤ 7 := (monotone (pad := false)).1.2
  have lateMax : ∀ c, late c ≤ 7 := (monotone (pad := false)).2.1.2
  have left := ((fitsIff f.2.1 earlyMax).mp e).1
  have right := ((fitsIff g.2.1 lateMax).mp h).1
  refine ⟨agrees b,individual j g,outside j g h,enough j g h,fun d hd =>
    ⟨covered right j d hd,covered left i d hd⟩,?_⟩
  intro c m
  exact Nat.le_min.mpr ⟨affordable i f e earlyMax _ m,affordable j g h lateMax _ m⟩

def solo (w : Word) (i : Nat) (s : String) :=
  let u := s.toList ++ w
  i+u.length ≤ 32 ∧ filterPins (require i u)

instance (w : Word) (i : Nat) (s : String) : Decidable (solo w i s) := by
  unfold solo
  infer_instance

def choices (w : Word) (s : String) := (List.range 33).filter fun i => decide (solo w i s)
def options (w : Word) := Numbers.names.flatMap fun s => (choices w s).map fun i => (i,s)
def form (m : Shape) := require m.1 (m.2.2.1.toList ++ angle) ++ require m.2.1 (m.2.2.2.toList ++ distance)

def combine (a b : Nat × String) : Shape := (a.1,b.1,a.2,b.2)
def valid (a b : Nat × String) := Terms.apart (a.2.toList ++ angle) (b.2.toList ++ distance) a.1 b.1 ∧
  filterPins (form (combine a b))

instance (a b : Nat × String) : Decidable (valid a b) := by
  unfold valid Terms.apart
  infer_instance

def matchRows (a : Nat × String) (bs : List (Nat × String)) :=
  (bs.filter fun b => decide (valid a b)).map (combine a)
def finalRows (as bs : List (Nat × String)) := as.flatMap (matchRows · bs)

end Zodiac.Alternatives
