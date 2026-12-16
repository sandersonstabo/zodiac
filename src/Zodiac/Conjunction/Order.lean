import Zodiac.Conjunction.Criterion

namespace Zodiac.Conjunction

open Rotation Runs Counting Window Inverse Terms
open Projection (finalSign extras)
open Alternatives (partialKey visible contains records kept)

set_option maxRecDepth 8192
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char}

open Projection (grows respects selections selectedLength cardinal)

def sequence : Option Char → Word
  | none => "AMN0KEz[".toList
  | some _ => "AM[N0KEz".toList

def readOff (form : Option Char) (v : Word) :=
  let order := sequence form
  z13.map (fun c => atPos v (order.idxOf c))

theorem readKey (form : Option Char) (k : Key Char) :
    readOff form ((sequence form).map k) = z13.map k := by cases form <;> rfl

theorem arranged (form : Option Char) : (sequence form).Perm signs := by
  cases form <;> first | decide +kernel | change "AM[N0KEz".toList.Perm signs; decide +kernel

theorem recover (len : v.length = 8) (form : Option Char) :
    ∃ k : Key Char, (sequence form).map k = v := by
  have n := arranged form
  exact Marginal.Coincidence.render _ _ (n.nodup_iff.mpr (by decide +kernel)) (n.length_eq.trans len.symm)

theorem unique (form : Option Char) (n : v.length = 8) (m : u.length = 8)
    (eq : readOff form v = readOff form u) : v = u := by
  obtain ⟨k,rfl⟩ := recover n form
  obtain ⟨l,rfl⟩ := recover m form
  rw [readKey,readKey] at eq
  apply List.map_congr_left
  intro c mem
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ((arranged form).subset mem)
  have res := congrArg (fun w : Word => atPos w i) (Window.agrees eq)
  rwa [aligned hi,aligned hi] at res

def big : Option Char → Word
  | none => "EILNORST".toList
  | some _ => "EILORSTW".toList

def sets (pad extend : Bool) (form : Option Char) :=
  let h := big form
  let a := common pad form
  let r := if extend then h else a
  match form with
  | none => ["O".toList,"ON".toList,h,h,r,a,a,a]
  | some _ => ["O".toList,"OR".toList,"ORW".toList,h,h,r,a,a]

def checkGrowth (u : Word) : (ps : List Word) → Decidable (grows u ps)
  | [] => isTrue trivial
  | p::ps => by
    haveI := checkGrowth p ps
    rw [grows]
    infer_instance

local instance (v : Word) (ps : List Word) : Decidable (grows v ps) := checkGrowth v ps

theorem staircase (pad extend : Bool) :
    ∀ t ∈ menu pad, grows [] (sets pad extend t) := by
  cases pad <;> cases extend <;> decide +kernel

theorem count (pad extend : Bool) : ∀ t ∈ menu pad,
    Projection.draws 0 (sets pad extend t) = total pad extend t := by
  cases pad <;> cases extend <;> decide +kernel

theorem length (pad extend : Bool) (form : Option Char) : (sets pad extend form).length = 8 := by
  cases form <;> rfl

end Zodiac.Conjunction
