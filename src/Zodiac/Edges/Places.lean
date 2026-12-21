import Zodiac.Edges.Classes

namespace Zodiac.Edges

open Rotation Overlap Transfer Correction
open Inverse (atPos)
open LastRow (orient)
open Forward (Near fill change clean)
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

variable {w u v t x y z : Word} {a b c : Char} {k : Key Char} {i j n : Nat}
variable {e : Outer} {f : Inner} {g : Cuts} {m : Reading} {r : Action} {s : Char}

structure Sites where
  nine : Nat
  last : Nat
  firstC : Nat
  secondC : Nat
  firstO : Nat
  secondO : Nat
  deriving DecidableEq

def places (e : Outer) (g : Cuts) : Sites :=
  let pos := adjusted g.1 g.2
  let start := pos 4
  ⟨if e.life then start-2 else 1, if e.death then pos 29 else 31,
   if e.life then start-1 else 0, if e.paradice then pos 21 + pos 29 - 26 else 25,
   if e.will then start + pos 8 - 6 else 5, if e.easy then pos 12 + pos 16 - 14 else 13⟩

def mask (c : Char) := if c = '9' ∨ c = 'C' ∨ c = 'O' ∨ c = ' ' then c else '?'

def silent (w : Word) := (w.map mask).reverse = w.map mask

instance (w : Word) : Decidable (silent w) := by unfold silent;infer_instance

theorem inside : ∀ g ∈ gaps, silent (support g).be ∧ silent (support g).an ∧
    silent (support g).one ∧ silent (support g).inWord := by decide +kernel

theorem muted (h : silent w) (b : Bool) : (orient b w).map mask = w.map mask := by
  cases b
  · rfl
  simpa [silent,orient,List.map_reverse] using h

theorem noEffect (h : g ∈ gaps) :
    (layout e f g).map mask = (layout e plain g).map mask := by
  obtain ⟨a,b,c,d⟩ := inside _ h
  simp only [layout,assemble,List.map_append,muted a,muted b,muted c,muted d]

def marks (p : Sites) (u : Word) :=
  u.length = 32 ∧ ' ' ∉ u ∧ u[p.nine]? = some '9' ∧ u[p.last]? = some '9' ∧
    u[p.firstC]? = some 'C' ∧ u[p.secondC]? = some 'C' ∧
    u[p.firstO]? = some 'O' ∧ u[p.secondO]? = some 'O'

instance (p : Sites) (u : Word) : Decidable (marks p u) := by unfold marks;infer_instance

def markedAt (e : Outer) (g : Cuts) :=
  marks (places e g) ((layout e plain g).map mask)

instance (e : Outer) (g : Cuts) : Decidable (markedAt e g) := by unfold markedAt;infer_instance

theorem placement : ∀ e ∈ outers, ∀ g ∈ gaps, markedAt e g := by
  intro e _
  obtain ⟨a,b,c,d,z⟩ := e
  revert d z
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem sitesFor (h : g ∈ gaps) :
    marks (places e g) (layout e f g) := by
  have m : marks (places e g) ((layout e f g).map mask) := by
    rw [noEffect h]
    exact placement e (everyOuter e) g h
  obtain ⟨l,r,a,b,c,d,o,p⟩ := m
  have recover (u : Word) (n : Nat) (s : Char) (z : s ≠ '?') (q : (u.map mask)[n]? = some s) :
      u[n]? = some s := by
    rw [List.getElem?_map] at q
    obtain ⟨b,h,i⟩ := Option.map_eq_some_iff.mp q
    rw [h]
    unfold mask at i
    split at i
    · rw [i]
    exact (z i.symm).elim
  refine ⟨by simpa using l,?_,recover _ _ _ (by decide) a,recover _ _ _ (by decide) b,
    recover _ _ _ (by decide) c,recover _ _ _ (by decide) d,
    recover _ _ _ (by decide) o,recover _ _ _ (by decide) p⟩
  exact fun q => r (List.mem_map.mpr ⟨' ',q,by decide⟩)

end Zodiac.Edges
