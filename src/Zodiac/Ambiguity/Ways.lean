import Zodiac.Ambiguity.Statements

namespace Zodiac.Ambiguity

open Rotation Runs Counting Window Inverse Terms
open Projection (grows respects selections selectedLength)
open Conjunction (short readOff sequence big)

set_option maxRecDepth 8192
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {ps : List Word} {p : Word} {event : Nat → Bool}

def marked (q w : Word) := w.filter (fun c => c ∈ q)

def drawn (q : Word) (event : Nat → Bool) (u : Word) (ps : List Word) (v : Word) :=
  selections u ps v ∧ event (q.length - (marked q (u ++ v)).length) = true

def ways (q : Word) (event : Nat → Bool) : Nat → Nat → List Word → Nat
  | _,m,[] => if event (q.length - m) then 1 else 0
  | n,m,p::ps =>
    let a := (marked q p).length - m
    let b := p.length - n - a
    a * ways q event (n+1) (m+1) ps + b * ways q event (n+1) m ps

theorem setSize (nd : v.Nodup) : Size (fun c => c ∈ v) v.length :=
  ⟨v,nd,rfl,fun _ => Iff.rfl⟩

theorem markedSize (q : Word) (nd : v.Nodup) :
    Size (fun c => c ∈ v ∧ c ∈ q) (marked q v).length := by
  apply (setSize (nd.filter (fun c => c ∈ q))).transport
  intro c
  simp

theorem sizes (q : Word) (sub : u ⊆ p) (nd : u.Nodup) (np : p.Nodup) :
    let a := (marked q p).length - (marked q u).length
    Size (fun c => (c ∈ p ∧ c ∉ u) ∧ c ∈ q) a ∧
    Size (fun c => (c ∈ p ∧ c ∉ u) ∧ c ∉ q) (p.length - u.length - a) := by
  let a := (marked q p).length - (marked q u).length
  have markedIn : Size (fun c => (c ∈ p ∧ c ∉ u) ∧ c ∈ q) a := by
    apply ((markedSize q np).diff (markedSize q nd) (fun _ h => ⟨sub h.1,h.2⟩)).transport
    intro c
    exact ⟨fun h => ⟨⟨h.1.1,fun g => h.2 ⟨g,h.1.2⟩⟩,h.1.2⟩,
      fun h => ⟨⟨h.1.1,h.2⟩,fun g => h.1.2 g.1⟩⟩
  refine ⟨markedIn,?_⟩
  have all := (setSize np).diff (setSize nd) (fun _ h => sub h)
  apply (all.diff markedIn (fun _ h => h.1)).transport
  intro c
  exact ⟨fun h => ⟨h.1,fun g => h.2 ⟨h.1,g⟩⟩,fun h => ⟨h.1,fun g => h.2 g.2⟩⟩

theorem appendLength (q u : Word) (a : Char) :
    (marked q (u ++ [a])).length = (marked q u).length + if a ∈ q then 1 else 0 := by
  by_cases h : a ∈ q <;> simp [marked,h]

end Zodiac.Ambiguity
