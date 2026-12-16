import Zodiac.Whole.Agree
import Zodiac.Whole.Angles
import Zodiac.Whole.Distances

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

def spellings := references.flatMap outcomes

def passed (y : Word) :=
  y.length == 32 && pair y 0 25 && pair y 1 31 && pair y 5 13 && !pair y 8 25

theorem allChecked : references.all checked = true := by
  apply List.all_eq_true.mpr
  intro w h
  have m := List.mem_map_of_mem (f:=reveal) h
  rw [agreesAll] at m
  obtain ⟨u,_,e⟩ := List.mem_map.mp m
  exact congrArg Prod.fst e.symm

theorem outcomeTable : references.map outcomes = rows := by
  have e := congrArg (List.map Prod.snd) agreesAll
  simpa [proofs,List.map_map,Function.comp_def,reveal] using e

theorem literalTable : spellings = rows.flatten := by
  rw [spellings,List.flatMap_def,outcomeTable]

theorem allPassed : spellings.all passed = true := by
  rw [literalTable]
  decide +kernel

theorem nonempty : references.all (fun w => !(outcomes w).isEmpty) = true := by
  have n : rows.all (fun l => !l.isEmpty) = true := by decide +kernel
  rw [← outcomeTable,List.all_map] at n
  exact n

theorem sourceCount : references.length = 98 ∧ references.Nodup := by decide +kernel
theorem literalCount : spellings.length = 118 ∧ spellings.Nodup := by
  rw [literalTable]
  decide +kernel

end Zodiac.Whole
