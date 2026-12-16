import Zodiac.Whole.Descriptions

namespace Zodiac.Whole

open Rotation Window Inverse
open Forward (Near)
open Grammar (Expr)
open Local (menu joins text headText)

set_option maxRecDepth 32768
set_option maxHeartbeats 98000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {d link : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {q p : Expr} {s : String}

open Forward (edits change fill literal clean)

theorem decode (h : v ∈ edits w) (n : clean w) (a : Char) : Near w (fill v a) := by
  induction w generalizing v with
  | nil =>
    simp [edits] at h
    rcases h with rfl|rfl
    · exact .done
    exact .add a []
  | cons c w ih =>
    have no : c ≠ ' ' := fun e => n (by simp [e])
    have ok : clean w := fun e => n (List.mem_cons_of_mem _ e)
    simp only [edits,List.mem_cons,List.mem_append,List.mem_map] at h
    rcases h with (rfl|rfl|rfl|g)|⟨u,e,rfl⟩
    · rw [literal ok]
      exact .omit c _
    · change Near _ (a::fill w a)
      rw [literal ok]
      exact .replace c a _
    · change Near _ (a::fill (c::w) a)
      rw [literal n]
      exact .add a _
    · cases w with
      | nil => contradiction
      | cons d w =>
        simp only [Forward.flip,List.mem_singleton] at g
        subst v
        have cl : clean (d::c::w) := by
          simp only [clean,List.mem_cons,not_or] at *
          exact ⟨n.2.1,n.1,n.2.2⟩
        rw [literal cl]
        exact .reverse c d w
    · rw [fill,List.map_cons,change,ite_eq_right no]
      exact .keep c (ih e ok)

theorem letter (a : Char) (h : i < w.length) : atPos (fill w a) i = change a (atPos w i) := by
  simp [atPos,fill,List.getD_eq_getElem?_getD,h]

def agrees (w : Word) (i j : Nat) :=
  atPos w i == atPos w j || atPos w i == ' ' || atPos w j == ' '

theorem agreesOf (p : i < w.length) (q : j < w.length)
    (h : atPos (fill w a) i = atPos (fill w a) j) : agrees w i j = true := by
  rw [letter _ p,letter _ q] at h
  simp [agrees]
  unfold change at h
  split at h
  · exact .inl (.inr ‹_›)
  split at h
  · exact .inr ‹_›
  exact .inl (.inl h)

def feasible (w : Word) :=
  w.length == 32 && agrees w 0 25 && agrees w 1 31 && agrees w 5 13

theorem good (h : copiesAgree (fill w a)) : feasible w = true := by
  have l : w.length = 32 := by simpa [fill] using h.1
  obtain ⟨r,s,t⟩ := applies h
  simp only [feasible,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨⟨l,agreesOf (by omega) (by omega) r⟩,agreesOf (by omega) (by omega) s⟩,
    agreesOf (by omega) (by omega) t⟩

end Zodiac.Whole
