import Zodiac.Transfer.Limits

namespace Zodiac.Transfer

open Rotation Overlap
open Inverse (atPos)
open Forward (Near fill change clean edits)
open Local (menu joins text headText)
open Grammar (Expr)

set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

variable {w u v t x y z : Word} {a b c : Char} {k : Key Char} {i j n : Nat} {d : Bool}
variable {q r : Expr} {s : String} {p : Slot} {g : Record}

theorem offset (h : Near w y) : ∃ i, i ≤ w.length ∧ Whole.alignedAt w y i := by
  induction h with
  | done => exact ⟨0,by simp,.inr (.inr (.inl ⟨rfl,fun _ _ => rfl⟩))⟩
  | keep c g ih =>
    obtain ⟨i,l,r⟩ := ih
    exact ⟨i+1,by simpa using l,Whole.prepend r c⟩
  | replace a b w =>
    refine ⟨0,Nat.zero_le _,.inr (.inr (.inl ⟨rfl,?_⟩))⟩
    rintro (_|j) h
    · contradiction
    rfl
  | add a w =>
    refine ⟨0,Nat.zero_le _,.inl ⟨rfl,?_⟩⟩
    rintro (_|j) h
    · contradiction
    rfl
  | «omit» a w => exact ⟨0,Nat.zero_le _,.inr (.inl ⟨rfl,fun _ => rfl⟩)⟩
  | reverse a b w =>
    refine ⟨0,Nat.zero_le _,.inr (.inr (.inr ⟨rfl,?_⟩))⟩
    rintro (_|(_|j)) <;> rfl

theorem same (w : Word) : Near w w := by
  induction w with
  | nil => exact .done
  | cons a w h => exact .keep a h

theorem stamped {f : Nat → Char} (m : i < 32) : atPos (stamp f) i = f i := by
  simp [atPos,stamp,List.getD_eq_getElem?_getD,m]

theorem size (f : Nat → Char) : (stamp f).length = 32 := by simp [stamp]

theorem expansion {f : Nat → Char} (l : y.length = 32)
    (m : ∀ j, j < 32 → atPos y j = change b (f j)) : y = fill (stamp f) b := by
  have e : (fill (stamp f) b).length = 32 := by simp [fill,size]
  refine List.ext_getElem (l.trans e.symm) ?_
  intro j h g
  have t := m j (by omega)
  rw [← stamped (f:=f) (i:=j) (by omega),← Whole.letter b (by rw [size];omega)] at t
  simpa [atPos,List.getD_eq_getElem?_getD,h,g] using t

theorem fixed (v : clean w) (b : Char) (l : i < w.length) :
    change b (atPos w i) = atPos w i := by
  rw [← Whole.letter _ l, Forward.literal v]

theorem inert (a : Char) : change ' ' a = a := by simp [change];exact Eq.symm

theorem represented (h : Near w y) (l : y.length = 32) (s : solved w = true) :
    ∃ f b, y = fill (stamp f) b ∧ decideCase w f = true := by
  simp only [solved,Bool.and_eq_true,Bool.not_eq_true'] at s
  have c : clean w := by simpa [clean] using s.1.1
  have r := s.2
  obtain ⟨i,lim,g⟩ := offset h
  rcases g with m|m|m|m
  · have t := m.1
    have n : w.length = 31 := by omega
    simp only [trials,n,beq_self_eq_true,ite_true] at r
    refine ⟨extra w i,atPos y i,expansion l ?_,List.all_eq_true.mp r _ (List.mem_range.mpr (by omega))⟩
    intro j hj
    unfold extra
    split
    · subst j; simp [change]
    · rename_i hji
      rw [m.2 j hji,fixed c _ (by split <;> omega)]
  · have t := m.1
    have n : w.length = 33 := by omega
    simp [trials,n] at r
    refine ⟨missing w i,' ',expansion l ?_,r i (by omega)⟩
    intro j _
    rw [inert]
    exact m.2 j
  · have t := m.1
    have n : w.length = 32 := by omega
    simp [trials,n] at r
    refine ⟨steady w i,atPos y i,expansion l ?_,(r i (by omega)).1⟩
    intro j hj
    unfold steady
    split
    · subst j; simp [change]
    · rename_i hji
      rw [m.2 j hji,fixed c _ (by omega)]
  · have t := m.1
    have n : w.length = 32 := by omega
    simp [trials,n] at r
    refine ⟨swap w i,' ',expansion l ?_,(r i (by omega)).2⟩
    intro j _
    rw [inert]
    rw [m.2 j]
    unfold swap
    congr 1;split
    · rfl
    · split <;> omega

end Zodiac.Transfer
