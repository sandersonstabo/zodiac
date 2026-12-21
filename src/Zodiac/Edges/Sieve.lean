import Zodiac.Edges.Table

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

def evaluated (e : Outer) := gaps.all fun g => evaluate (places e g)

theorem census : ∀ e ∈ outers, evaluated e = true := by
  intro e _
  obtain ⟨a,b,c,d,z⟩ := e
  revert d z
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem managed {t : Trial} (l : g ∈ gaps) (h : t ∈ pool)
    (c : compatible (places e g) t) : t ∈ frontier (places e g) :=
  listed h c (computed (List.all_eq_true.mp (census _ (everyOuter e)) _ l))

end Zodiac.Edges
