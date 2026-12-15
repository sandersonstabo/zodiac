import Zodiac.Framed.Basic
import Zodiac.Partial.Criterion

namespace Zodiac.Framed

open Rotation Clues Partial Separators

inductive Plan where
  | earliest | skipC | skipH | skipE | lastC | lastH | lastE
deriving DecidableEq

open Plan

def plans := [earliest,skipC,skipH,skipE,lastC,lastH,lastE]

theorem plan_mem (t : Plan) : t ∈ plans := by cases t <;> decide +kernel

def price : Plan → Nat
  | skipC | skipH | skipE => 2
  | _ => 1

def offset : Plan → Nat
  | lastC => 26
  | lastH => 25
  | lastE => 24
  | _ => 14

def Applies (w : Reading) : Plan → Prop
  | earliest => Early w
  | skipC => w.n = 'C'
  | skipH => w.n = 'H'
  | skipE => w.n = 'E'
  | lastC => LastC w
  | lastH => LastH w
  | lastE => LastE w

def marks (w : Reading) : Mask := [('E',w.e),('N',w.n),('z',w.z),('K',w.k)]

def extra : Plan → Mask
  | earliest => [('T','N'),('G','C'),('X','H'),('6','E'),('F','S')]
  | skipC => [('T','N'),('X','H'),('6','E'),('F','S')]
  | skipH => [('T','N'),('G','C'),('6','E'),('F','S')]
  | skipE => [('T','N'),('G','C'),('X','H'),('F','S')]
  | lastC => [('L','N'),('P','H'),('W','E'),('9','S')]
  | lastH => [('L','C'),('P','E'),('W','S')]
  | lastE => [('C','N'),('L','H'),('P','S')]

def guide (t : Plan) : Mask := ('0',' ') :: ('O','_') :: (frame ++ extra t)

def material (w : Reading) (t : Plan) := marks w ++ guide t

def labels := "RADINSCHE _".toList

def guard (a : Char) (s : Word) : Prop :=
  (a ∈ [' ','_'] → s = []) ∧
  ('N' ∈ s → a ∉ "RADNS".toList ∧ 'E' ∉ s) ∧
  (a = 'I' → 'E' ∉ s ∧ 'z' ∉ s ∧ 'K' ∉ s)

def permit (a : Char) (s : Word) : Plan → Prop
  | earliest => 'N' ∈ s → a ∉ "CHE".toList
  | skipC => 'N' ∈ s ↔ a = 'C'
  | skipH => 'N' ∈ s ↔ a = 'H'
  | skipE => 'N' ∈ s ↔ a = 'E'
  | lastC => ('N' ∈ s ↔ a = 'C') ∧ ('z' ∈ s ↔ a = 'C') ∧
      (a = 'S' → 'K' ∉ s) ∧ (a ∈ "NHE".toList → 'E' ∈ s → 'K' ∉ s)
  | lastH => ('N' ∈ s ↔ a = 'H') ∧ ('z' ∈ s ↔ a = 'H') ∧ ('E' ∈ s ↔ a = 'N')
  | lastE => ('N' ∈ s ↔ a = 'E') ∧ ('z' ∈ s ↔ a = 'E') ∧ ('E' ∈ s ↔ a = 'C') ∧
      (a = 'N' → 'K' ∉ s)

set_option synthInstance.maxSize 2048
instance (a : Char) (s : Word) : Decidable (guard a s) := by unfold guard; infer_instance
instance (a : Char) (s : Word) (t : Plan) : Decidable (permit a s t) := by
  cases t <;> unfold permit <;> infer_instance

theorem keys (w : Reading) : signs (marks w) = ['E','N','z','K'] := rfl

theorem inGroup (w : Reading) (a : Char) :
    fiber (marks w) a ∈ subsets ['E','N','z','K'] := by
  let k := fun c => if c = 'E' then w.e else if c = 'N' then w.n else if c = 'z' then w.z else w.k
  have eq : fiber (marks w) a = ['E','N','z','K'].filter (fun b => k b == a) := by
    simp [marks,signs,fiber,k,List.filter_cons]
    repeat' first | rfl | split
  rw [eq]
  exact filter_in_subsets _ _

theorem guarded {w : Reading} (cap : inputs w ⊆ alphabet) (ok : Base w) (a : Char) :
    guard a (fiber (marks w) a) := by
  unfold guard
  refine ⟨?_,?_,?_⟩
  · intro used
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c hc
    have known : a ∈ inputs w := value_iff.mpr ⟨c,fiber_iff.mp hc⟩
    have outside : ∀ b ∈ [' ','_'], b ∉ alphabet := by decide +kernel
    exact outside _ used (cap known)
  · simp [fiber_iff,marks]
    unfold Base at ok
    grind
  · simp [fiber_iff,marks]
    simp [Base] at ok
    grind

theorem permitted {w : Reading} {t : Plan} (h : Applies w t) (a : Char) :
    permit a (fiber (marks w) a) t := by
  cases t <;> simp [Applies,permit,Early,LastC,LastH,LastE,fiber_iff,marks] at * <;> grind

end Zodiac.Framed
