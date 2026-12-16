import Zodiac.Twins.Unique

namespace Zodiac.Twins

open Rotation Overlap Copied

set_option maxRecDepth 32768
set_option maxHeartbeats 86000000
set_option synthInstance.maxSize 2048

variable {α : Type} [DecidableEq α] {k : Key α} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

def prior := "C9J|#".toList
def between := "k[AMf8?".toList
def after := "RTGX6FDVj%HCELzPW9".toList

theorem endpoints : Endpoints := by
  intro k z g
  obtain ⟨rfl,h⟩ := necessary k z g
  have table (v : Word) (m : v ⊆ repaired) : v.map k = v.map witnessKey :=
    List.map_congr_left fun _ p => known h (m p) _
  have first : z32.map k = literal := (table z32 (by decide +kernel)).trans rfl
  have last : other.map k = alternate := (table other (by decide +kernel)).trans rfl
  have eq : k 'z' = k 'O' := (known h (c:='z') (by decide +kernel) ('B','G','J')).trans
    (known h (c:='O') (by decide +kernel) ('B','G','J')).symm
  have e : project k (k 'O') between = [] := by
    have t : 'I' ∉ between.map witnessKey := by decide +kernel
    rw [project,List.filter_eq_nil_iff]
    intro b p v
    have f : k 'O' = 'I' := known h (by decide +kernel) ('B','G','J')
    have l := (decide_eq_true_eq.mp v).trans f
    rw [← table between (by decide +kernel)] at t
    exact t (List.mem_map.mpr ⟨b,p,l⟩)
  have pair := uniquePair k z13 prior between after 'O' 'z'
    (by decide +kernel) (by decide +kernel) eq e g.2.2
  have twin : same k repaired other :=
    (characterization k prior between after 'O' (by decide +kernel)).mpr e
  refine ⟨first,last,twin,pair.2,?_⟩
  intro i
  constructor
  · intro w
    rcases (pair.2 i).mp w.2.2 with t|rfl
    · exact t
    have a : other.map k = sentence := (necessary _ _ w).2
    exact False.elim ((by decide +kernel : alternate ≠ sentence) (last.symm.trans a))
  rintro rfl
  exact g

end Zodiac.Twins
