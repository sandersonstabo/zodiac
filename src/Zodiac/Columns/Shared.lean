import Zodiac.Columns.Population
import Zodiac.Columns.Statements

namespace Zodiac.Columns

open Counting

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def upper := [3,9,10,15,16,17,18,20,21,22,25,27,28,30,31]
def other := [4,5,7,8,11,12,13,19,23,24,29]

theorem classes : available true = upper ∧ available false = other ∧
    upper.Nodup ∧ other.Nodup := by decide +kernel

def distinct (q : Triple) := q.1 != q.2.1 && q.1 != q.2.2 && q.2.1 != q.2.2

def trials (a e m : List Nat) := (cartesian a (cartesian e m)).filter distinct

theorem valid (a e m : List Nat) (p : Triple) : p ∈ trials a e m ↔
    p.1 ∈ a ∧ p.2.1 ∈ e ∧ p.2.2 ∈ m ∧ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 := by
  simp only [trials,List.mem_filter,cartesianMem,distinct,Bool.and_eq_true,bne_iff_ne,and_assoc]

theorem nd {a e m : List Nat} (ha : a.Nodup) (he : e.Nodup) (hm : m.Nodup) :
    (trials a e m).Nodup :=
  List.Pairwise.filter _ (cartesianNd ha (cartesianNd he hm))

theorem initial : Size triple 2730 := by
  have hu := classes.2.2.1
  refine ⟨trials upper upper upper,nd hu hu hu,by decide +kernel,fun p => ?_⟩
  rw [valid,triple,classes.1]

instance (c : Char) (n : Nat) : Decidable (shows c n) := by unfold shows;infer_instance

def allow (c : Char) (ns : List Nat) := ns.filter (fun n => (column source n).contains c)

def accepted := trials (allow 'A' upper) (allow 'E' upper) (allow 'M' upper)

theorem eligible (c : Char) (n : Nat) (ns : List Nat) :
    n ∈ allow c ns ↔ n ∈ ns ∧ shows c n := by simp [allow,shows]

theorem masks : allow 'A' upper = [9,10,15,17,22,27,28,30] ∧
    allow 'E' upper = [10,17,27,30] ∧ allow 'M' upper = [3,10,17,18,20,21,27,31] ∧
    allow 'z' other = [7,12,24,29] := by decide +kernel

theorem matched : Size (fun p => triple p ∧ agrees p) 194 := by
  obtain ⟨a,e,m,_⟩ := masks
  have hu := classes.2.2.1
  refine ⟨accepted,nd (List.Pairwise.filter _ hu) (List.Pairwise.filter _ hu)
    (List.Pairwise.filter _ hu),?_,?_⟩
  · rw [accepted,a,e,m];decide +kernel
  · intro p
    simp only [accepted,valid,eligible,triple,agrees,classes.1]
    grind

instance (p : Triple) : Decidable (spaced p) := by unfold spaced;infer_instance

theorem spacedSeven (p : Triple) : (triple p ∧ spaced p) ↔ p ∈ seven := by
  have h : (trials upper upper upper).filter (fun q => decide (spaced q)) = seven := by decide +kernel
  rw [← h,List.mem_filter,valid,triple,classes.1,decide_eq_true_iff]

theorem spacedThree (p : Triple) : (triple p ∧ spaced p ∧ agrees p) ↔ p ∈ hits := by
  rw [← and_assoc,spacedSeven]
  have check : seven.filter (fun q => decide (shows 'A' q.1 ∧ shows 'E' q.2.1 ∧ shows 'M' q.2.2)) = hits := by
    decide +kernel
  rw [← check]
  simp [agrees]

theorem shared : Shared := by
  have ho := classes.2.2.2
  have free : Size (fun z => z ∈ available false) 11 :=
    ⟨other,ho,rfl,fun n => by rw [classes.2.1]⟩
  have chosen : Size (fun z => z ∈ available false ∧ shows 'z' z) 4 := by
    refine ⟨allow 'z' other,List.Pairwise.filter _ ho,by rw [masks.2.2.2];rfl,fun z => ?_⟩
    rw [eligible,classes.2.1]
  exact ⟨initial,matched,initial.prod free,matched.prod chosen,by decide +kernel,
    by decide +kernel,spacedSeven,spacedThree,by unfold shows;decide +kernel,by decide +kernel⟩

end Zodiac.Columns
