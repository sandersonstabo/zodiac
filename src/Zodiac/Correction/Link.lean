import Zodiac.Correction.Geometry

namespace Zodiac.Correction

open Rotation Overlap Transfer
open Inverse (atPos)
open Forward (Near fill change clean edits)
open Local (menu joins text headText)
open Grammar (Expr)

set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

variable {w u v t x y z : Word} {a b c : Char} {k : Key Char} {i j n : Nat} {d : Bool}
variable {q r : Expr} {s : String} {p : Slot} {g : Record}
variable {act : Action} {b₀ : Char}

def select (k : Key Char) := if k 'K' = 'T' then 'K' else 'V'

def already (u v x : Word) (k : Key Char) :=
  admits u v x k ∧ joint x u k ∧ Runs.alphabetic k ∧ v ⊆ z13 ++ z32

def Link : Prop := ∀ i j, i < j → j < 34 → ∀ x ∈ Survivor.readings, ∀ v k,
    already (Flips.projected i j) v x k ↔
      j < 4 ∧ Survivor.valid k ∧ v = Survivor.tape.set 5 (select k)

def Blocks : Prop := ∀ d : Bool,
    ((Survivor.codes d).filter fun q => select (Survivor.fill q) == 'K').length =
      (if d then 90 else 110) ∧
    ((Survivor.codes d).filter fun q => select (Survivor.fill q) == 'V').length =
      (if d then 1350 else 2090)

theorem valueO (h : Survivor.valid k) : k 'O' = 'C' := by
  rw [Survivor.known h.2.1 (by decide +kernel : 'O' ∈ Survivor.tape) ('A','A','A')]
  rfl

theorem valueV (h : Survivor.valid k) : k 'V' = 'T' := by
  rw [Survivor.known h.2.1 (by decide +kernel : 'V' ∈ Survivor.tape) ('A','A','A')]
  rfl

theorem expected (h : Survivor.valid k) : k (select k) = 'T' := by
  unfold select
  split
  · assumption
  exact valueV h

theorem placement (h : Survivor.valid k) :
    (Survivor.tape.set 5 (select k)).map k = seventyFour := by
  rw [List.map_set,h.2.1,expected h]
  rfl

theorem forced (m : x ∈ Survivor.readings) (h : Survivor.valid k)
    (u : joint x (Survivor.tape.set 5 'V') k) : k 'K' ≠ 'T' := by
  intro e
  have r := Survivor.restrict (a:='T') (u:=['V','K']) u (by simp [e,valueV h])
  have f : 'K' ∈ retain ['V','K'] x :=
    (by decide +kernel : ∀ t ∈ Survivor.readings, 'K' ∈ retain ['V','K'] t) _ m
  have z : 'K' = 'V' := doubled r (.inr (by decide +kernel)) (.inl f)
  contradiction

theorem corrected (m : x ∈ Survivor.readings) (h : Survivor.valid k)
    (r : admits Survivor.tape v x k) (p : v ⊆ z13 ++ z32)
    (d : answer Survivor.tape v seventyFour) (e : v.map k = seventyFour) :
    v = Survivor.tape.set 5 (select k) := by
  have t : ∀ b, (Survivor.tape.set 13 b).map k ≠ seventyFour := by
    intro b eq
    rw [List.map_set,h.2.1] at eq
    have z : 'C' = 'T' := congrArg (fun u => atPos u 5) eq
    contradiction
  rcases d with ⟨_,⟨q,_⟩|⟨q,_⟩|⟨_,⟨b,f,rfl⟩|⟨b,_,rfl⟩⟩⟩|⟨_,q,_⟩
  · exact False.elim ((by decide +kernel : seventyFour ≠ reduced) q)
  · exact False.elim ((by decide +kernel : seventyFour ≠ seventyTwo) q)
  · have g : b ∈ Survivor.tape.set 5 b := by
      change b ∈ '9'::'C'::'J'::'|'::'#'::b::Survivor.tape.drop 6
      simp
    have n := f.resolve_right fun n => n (p g)
    change b ∈ ['V','K'] at n
    simp only [List.mem_cons,List.not_mem_nil,or_false] at n
    rcases n with rfl|rfl
    · rw [select,ite_eq_right (forced m h r.2.2)]
    rw [List.map_set,h.2.1] at e
    have a : k 'K' = 'T' := congrArg (fun u => atPos u 5) e
    rw [select,ite_eq_left a]
  · exact False.elim (t _ e)
  exact False.elim ((by decide +kernel : seventyFour ≠ ninety) q)

end Zodiac.Correction
