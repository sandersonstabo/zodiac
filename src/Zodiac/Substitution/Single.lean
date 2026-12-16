import Zodiac.Substitution.Statements
import Zodiac.Planting.Images

namespace Zodiac.Substitution

open Partial Planting

def ways (c : Cell) := if ok c then c.2.length-1 else c.2.length

theorem perm : ∀ a ∈ alphabet, (a :: alternatives a).Perm alphabet := by decide +kernel

theorem changes {a : Char} (mem : a ∈ alphabet) : (alternatives a).length = 25 := by
  have len := (perm _ mem).length_eq
  rw [List.length_cons,show alphabet.length=26 by decide +kernel] at len
  omega

theorem options {c : Cell} (good : safe c) :
    mass (alternatives c.1) (fun a => if a ∈ c.2 then 1 else 0) = ways c := by
  let f := fun a => if a ∈ c.2 then 1 else 0
  have whole : mass alphabet f = c.2.length := by
    have sum := restricted (by decide +kernel : alphabet.Nodup) good.2.1 good.2.2 (fun _ => 1)
    rw [sum,constant (n:=1) (by intros; rfl),Nat.mul_one]
  have eq := ((perm _ good.1).map f).sum_nat
  change f c.1 + mass (alternatives c.1) f = mass alphabet f at eq
  rw [whole] at eq
  change mass (alternatives c.1) f = ways c
  by_cases hit : c.1 ∈ c.2
  · have one : f c.1=1 := by simp [f,hit]
    simp only [ways,ok,decide_eq_true hit,↓reduceIte]
    omega
  have zero : f c.1=0 := by simp [f,hit]
  simp only [ways,ok,decide_eq_false hit,Bool.false_eq_true,↓reduceIte]
  omega

theorem exactCons (c : Cell) (t : Run) :
    exactFit (c::t) = (if ok c then 1 else 0) * exactFit t := by
  unfold exactFit
  rw [List.all_cons]
  cases ok c <;> cases t.all ok <;> rfl

theorem recur {c : Cell} (hc : safe c) (t : Run) :
    correct (c::t) = exactFit t * ways c + (if ok c then 1 else 0) * correct t := by
  rw [correct,attempts,List.map_append,List.sum_append,List.map_map,List.map_map]
  change mass (alternatives c.1) (fun a => exactFit ((a,c.2)::t)) +
    mass (attempts t) (fun v => exactFit (c::v)) = _
  unfold correct
  rw [← options hc,← scale]
  congr 1
  · apply same
    intro a _
    rw [exactCons,Nat.mul_comm]
    simp [ok]
  have eq := scale (attempts t) exactFit (if ok c then 1 else 0)
  exact (same (fun a _ => exactCons c a)).trans eq

end Zodiac.Substitution
