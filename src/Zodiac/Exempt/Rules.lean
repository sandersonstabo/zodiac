import Zodiac.Exempt.Statements
import Zodiac.Connected.Separation
import Zodiac.Interior.Predecessor

namespace Zodiac.Exempt

open Rotation Runs Window Inverse
open Whole (reading)
open Connected (rotates)

set_option maxRecDepth 32768
set_option maxHeartbeats 96000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {l : Links} {u v w x y z e : Word} {i j n : Nat} {a b c : Char}

open Alphabet (NoDouble edges follows)

def backwards (r : Word) :=
  let links := edges (retain r z13).reverse ++ edges (retain r z32).reverse
  ∀ d ∈ links, ∀ t ∈ links, d.1 = t.1 → d.2 = t.2

instance (r : Word) : Decidable (backwards r) := by
  unfold backwards
  infer_instance

theorem forbidden : ∀ r ∈ rules, r ⊆ z32 ∧ ¬ (NoDouble r ∧ backwards r) := by decide +kernel

theorem sameClass (q : ∀ c ∈ w, k c = a) (h : rotates k a) :
    Common (retain w z13) (retain w z32) := by
  have erase (t : Word) : retain w (project k a t) = retain w t := by
    unfold retain project
    rw [List.filter_filter]
    apply List.filter_congr
    intro c _
    by_cases mem : c ∈ w
    · simp [mem,q c mem]
    simp [mem]
  rw [← erase z13,← erase z32]
  exact filter_common _ h

theorem useRule (r : w ∈ rules) (s : ∀ c ∈ w, k c = a) : ¬ rotates k a := by
  intro h
  obtain ⟨m,n⟩ := forbidden _ r
  apply n
  constructor
  · intro i u j v d
    have t := sameClass (w:=[i,j]) (k:=k) (a:=a) (by simp [s i u,s j v]) h
    have absent : ¬ (List.IsInfix [i,i] (retain [i,j] z13) ∨ List.IsInfix [i,i] (retain [i,j] z32)) :=
      fun e => d (doubled t e (.inr (by simp [retain,m v]))).symm
    exact not_or.mp absent
  obtain ⟨f,u,v⟩ := common_walk (Interior.reverseCommon (sameClass s h))
  have g (p : Char × Char) (mem : p ∈ edges (retain w z13).reverse ++ edges (retain w z32).reverse) :
      f p.1 = p.2 := (List.mem_append.mp mem).elim (follows u p) (follows v p)
  exact fun i u j v e => (g i u).symm.trans ((congrArg f e).trans (g j v))

theorem resolved (h : z32.map k = y) (m : c ∈ z32) : value y c = k c := by
  subst y
  have l := List.idxOf_lt_length_iff.mpr m
  rw [value,Connected.character k l]
  congr 1
  simp [atPos,List.getD_eq_getElem?_getD,l,List.getElem_idxOf l]

theorem forced (v : z32.map k = y) (m : a ∈ base y) : ¬ rotates k a := by
  rw [base,List.mem_eraseDups] at m
  obtain ⟨r,b,q⟩ := List.mem_filterMap.mp m
  apply useRule b
  cases r with
  | nil => contradiction
  | cons c r =>
    simp [selected] at q
    intro s g
    have h := (forbidden _ b).1
    rw [← resolved v (h g)]
    rcases List.mem_cons.mp g with rfl|j
    · exact q.2
    exact (q.1 _ j).trans q.2

end Zodiac.Exempt
