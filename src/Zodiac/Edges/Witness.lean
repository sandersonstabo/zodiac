import Zodiac.Edges.Narrow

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

def witness (m : Reading) (p : Sites) (u : Word) : Word :=
  match m with
  | .plus | .four => u.set p.firstO '~'
  | .reduced => u.eraseIdx p.secondO
  | .ninety => u.set p.secondO '|'
  | .spelling => u

def key (v w : Word) : Key Char :=
  fun c => if c = 'N' then 'J' else if c = '0' then 'Z' else if c = 'K' then 'X' else value v w c

theorem editsOnly {p : Sites} (h : marks p u) (m : Reading) :
    if m = .spelling then u = witness m p u else Near u (witness m p u) := by
  obtain ⟨_,_,_,_,_,_,a,d⟩ := h
  have i := (List.getElem?_eq_some_iff.mp a).choose
  have j := (List.getElem?_eq_some_iff.mp d).choose
  cases m
  · exact replaced i
  · exact replaced i
  · exact dropped j
  · exact replaced j
  · rfl

def loop (v : Word) (k : Key Char) (x : Word) :=
  ∀ a ∈ Partial.alphabet, Survivor.passes x v k a

instance (v : Word) (k : Key Char) (x : Word) : Decidable (loop v k x) := by unfold loop;infer_instance

def enoughAt (e : Outer) (f : Inner) (g : Cuts) (m : Reading) :=
  let x := short e f
  let v := witness m (places e g) (layout e f g)
  let k := key v (word m)
  v.map k = word m ∧
  (∀ a ∈ z13 ++ z32 ++ v ++ x, k a ∈ Partial.alphabet) ∧
  if goal e f g m true then loop v k z13 ∧ loop v k x else loop v k []

instance (e : Outer) (f : Inner) (g : Cuts) (m : Reading) : Decidable (enoughAt e f g m) := by
  unfold enoughAt; dsimp only;infer_instance

def supported (e : Outer) (g : Cuts) (m : Reading) :=
  inners.all fun f => !(goal e f g m false) || decide (enoughAt e f g m)

def standard (a b : Bool) : Outer := ⟨true,a,b,true,false⟩

def window : Reading → List Cuts
  | .ninety => [(4,21),(8,21),(10,21),(12,21),(16,21),(19,21)]
  | _ => [(0,1)]

def splitForm (m : Reading) (g : Cuts) :=
  ∀ a b, supported (standard a b) g m = true

theorem allowedGaps : ∀ g ∈ gaps, ∀ m ∈ choices, ∀ easy : Bool,
    goal (standard false easy) plain g m false = true → g ∈ window m := by decide +kernel

theorem compact (t : g ∈ gaps) (h : goal e f g m false = true) :
    e = standard e.will e.easy ∧ g ∈ window m := by
  have r : edge e = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  have eq : e = standard e.will e.easy := by
    obtain ⟨l,w,a,p,d⟩ := e
    simp [edge] at r
    simp [standard,r.1.1,r.1.2,r.2]
  refine ⟨eq,allowedGaps _ t _ (everyReading _) e.easy ?_⟩
  rw [eq] at h
  simp [goal,expected,rule,edge,standard,regionFits,start] at h ⊢
  grind

end Zodiac.Edges
