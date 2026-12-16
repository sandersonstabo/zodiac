import Zodiac.Ends.Sizes
import Zodiac.Profiles.Subset

namespace Zodiac.Ends

open Rotation Counting

def shade (s : Word) (c a : Char) := if s.contains a then c else a

def paint (s : Word) (c : Char) (x : Word) := x.map (shade s c)

def remain (s x : Word) := x.filter fun a => !(s.contains a)

def color (s x : Word) := x.filter s.contains

def repaint (s : Word) : Word → Word → Word
  | [],_ => []
  | a::x,y =>
    if s.contains a then y.headD ' ' :: repaint s x y.tail else a :: repaint s x y

theorem withoutColor (s : Word) (c : Char) (hc : c ∈ s) (x : Word) :
    remain s (paint s c x) = remain s x ∧
    (color s (paint s c x)).length = (color s x).length := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons a x ih =>
    by_cases ha : a ∈ s
    · simp [remain,color,paint,shade,hc,ha] at ih ⊢
      exact ih
    · simp [remain,color,paint,shade,ha] at ih ⊢
      exact ih

theorem restoring (s : Word) (c : Char) (hc : c ∈ s) (x : Word) :
    repaint s (paint s c x) (color s x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    by_cases ha : a ∈ s
    · simp [repaint,paint,shade,color,ha,hc] at ih ⊢
      exact ih
    · simp [repaint,paint,shade,color,ha] at ih ⊢
      exact ih

theorem restoreInfo (s : Word) (c : Char) (x y : Word)
    (hx : ∀ a ∈ x, a ∈ s → a = c) (hy : y ⊆ s)
    (len : y.length = (color s x).length) :
    color s (repaint s x y) = y ∧ remain s (repaint s x y) = remain s x ∧
    paint s c (repaint s x y) = x := by
  induction x generalizing y with
  | nil =>
    have eq := List.length_eq_zero_iff.mp (show y.length = 0 from len)
    subst y
    exact ⟨rfl,rfl,rfl⟩
  | cons a x ih =>
    have tail : ∀ b ∈ x, b ∈ s → b = c := fun b hb => hx b (List.mem_cons_of_mem _ hb)
    by_cases ha : a ∈ s
    · have eq := hx a List.mem_cons_self ha
      cases y with
      | nil => simp [color,ha] at len
      | cons b y =>
        have hit : b ∈ s := hy List.mem_cons_self
        have r := ih y tail (fun _ h => hy (List.mem_cons_of_mem b h)) (by simpa [List.filter_cons,color,ha] using len)
        rw [repaint,ite_eq_left (List.contains_iff_mem.mpr ha),List.headD_cons,List.tail_cons]
        simp [color,remain,paint,shade,hit,ha] at r ⊢
        exact ⟨r.1,r.2.1,eq.symm,r.2.2⟩
    · have r := ih y tail hy (by simpa [List.filter_cons,color,ha] using len)
      rw [repaint,ite_eq_right (mt List.contains_iff_mem.mp ha)]
      simp [color,remain,paint,shade,ha] at r ⊢
      exact r

end Zodiac.Ends
