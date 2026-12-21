import Zodiac.Edges.Conflicts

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

def result (e : Outer) := gaps.all fun g =>
  (frontier (places e g)).all fun t => inners.all fun f => failure e f g t

theorem rejectedAll : ∀ e ∈ outers, result e = true := by
  intro e _
  obtain ⟨a,b,c,d,z⟩ := e
  revert z
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem necessary (l : g ∈ gaps) (h : weak m (layout e f g) x) :
    goal e f g m false = true ∧ (hostile x → goal e f g m true = true) := by
  obtain ⟨v,k,q,j⟩ := h
  obtain ⟨τ,c,s,rfl,rfl⟩ := narrow l q
  have n := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (rejectedAll _ (everyOuter e)) _ l) _ c) _ (everyInner f)
  have p := q.2
  dsimp only [failure] at n
  split at n
  · rename_i y
    refine ⟨y,fun t => ?_⟩
    rcases Bool.or_eq_true_iff.mp n with a|a
    · exact a
    exact (noRepeat p j t a).elim
  exact (noInternal p j n).elim

end Zodiac.Edges
