import Zodiac.Edges.Sufficient
import Zodiac.Edges.Examples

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

theorem answerAt (e : Outer) (f : Inner) (m : Reading) (l : g ∈ gaps) :
    let u := layout e f g
    let d := short e f
    (weak m u [] ↔ goal e f g m false = true) ∧
    (weak m u z13 ↔ goal e f g m true = true) ∧
    (weak m u d ↔ goal e f g m true = true) ∧
    (strong m u d ↔ goal e f g m true = true) := by
  have y (h : goal e f g m false = true) := enough l (available l h)
  have both (h : goal e f g m true = true) := (y (alone h)).2 h
  refine ⟨⟨fun r => (necessary l r).1,fun h => (y h).1⟩,
    ⟨fun r => (necessary l r).2 ink,fun h => (weaken (both h)).1⟩,
    ⟨fun r => (necessary l r).2 inkAlso,fun h => (weaken (both h)).2.1⟩,?_,both⟩
  exact fun t => (necessary l (weaken t).1).2 ink

theorem classification : Classified := by
  intro e f m i j l h
  dsimp only
  rw [projected l h,predicted l h,predicted l h]
  exact answerAt e f m (properties l h).1

theorem characterization : Characterization := by
  intro e f m
  constructor
  · rintro ⟨i,j,h,l,q⟩
    exact (Bool.and_eq_true_iff.mp ((classification e f m i j h l).2.2.2.mp q)).1
  intro t
  by_cases b : m = .ninety
  · refine ⟨12,21,by decide,by decide,(classification e f m 12 21 (by decide) (by decide)).2.2.2.mpr ?_⟩
    simp [expected,b,regionFits,start] at t ⊢
    grind
  refine ⟨0,1,by decide,by decide,(classification e f m 0 1 (by decide) (by decide)).2.2.2.mpr ?_⟩
  simp [expected,t,b]

def Counts : Prop :=
  outers.Nodup ∧ inners.Nodup ∧ outers.length * inners.length = 512 ∧
  ∀ m : Reading, ((outers.filter fun e => rule e m).length * inners.length = number m) ∧
    ∀ e f, signature e f m ↔ rule e m = true

theorem counts : Counts := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun m => ⟨?_,fun e f =>
    characterization e f m⟩⟩
  cases m <;> decide +kernel

end Zodiac.Edges
