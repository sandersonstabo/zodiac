import Zodiac.Intervals.Rating

namespace Zodiac.Intervals

open Counting Profiles

def ratings := panels.map rate

def dominates (v u : Rating) : Bool := decide (v.1 ≤ u.1 ∧ v.2 ≤ u.2)

def rank (v : Rating) := (ratings.filter (dominates v)).length

theorem fair {s t : Cells} (h : panel s) (g : panel t) :
    dominates (rate s) (rate t) = true ↔ noWorse t s := by
  rw [dominates,decide_eq_true_eq]
  constructor
  · exact fun cmp => ⟨_,_,earnsRate g,earnsRate h,cmp⟩
  rintro ⟨u,v,x,y,cmp⟩
  rw [←uniqueRating h y,←uniqueRating g x]
  exact cmp

theorem selectRatings (f : Rating → Bool) (P : Cells → Prop)
    (eq : ∀ s, panel s → (f (rate s) = true ↔ P s)) :
    Size (fun s => panel s ∧ P s) (ratings.filter f).length := by
  rw [ratings,List.filter_map,List.length_map]
  refine ⟨_,panelsNd.filter _,rfl,?_⟩
  intro s
  rw [List.mem_filter,panelMem]
  exact and_congr_right (eq s)

theorem rankAt {s : Cells} (h : panel s) : cutoff s (rank (rate s)) :=
  selectRatings _ _ (fun _ g => fair h g)

def top := ratings.filter fun u => decide (rank u ≤ 3)

theorem selectedNine :
    Size (fun s => panel s ∧ ∃ k, k ≤ 3 ∧ cutoff s k) top.length := by
  apply selectRatings
  intro s h
  rw [decide_eq_true_eq]
  constructor
  · exact fun small => ⟨_,small,rankAt h⟩
  rintro ⟨k,small,r⟩
  have eq : rank (rate s) = k := Size.unique (rankAt h) r
  exact eq.symm ▸ small

set_option maxRecDepth 8192
set_option maxHeartbeats 78000000

theorem fewer {m i j : Nat} (le : i ≤ j) : rank (m,j) ≤ rank (m,i) := by
  have sub : (ratings.filter (dominates (m,i))).filter (dominates (m,j)) =
      ratings.filter (dominates (m,j)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro v _
    apply Bool.eq_iff_iff.mpr
    simp only [dominates,Bool.and_eq_true,decide_eq_true_eq]
    omega
  unfold rank
  rw [←sub]
  exact List.length_filter_le _ _

def limit (m : Nat) : Nat := if m = 0 then 63 else if m = 1 then 62 else 27

theorem hinges : [0,1,2].all (fun m =>
    decide (rank (m,limit m) = 3 ∧ 3 < rank (m,limit m-1))) = true := by decide +kernel

theorem frontier (v : Rating) (h : v ∈ ratings) : rank v ≤ 3 ↔ limit v.1 ≤ v.2 := by
  have mem : v.1 ∈ [0,1,2] := by
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
    unfold rate
    simp only [List.mem_cons,List.not_mem_nil]
    split
    · simp
    split <;> simp
  have cert := of_decide_eq_true (List.all_eq_true.mp hinges v.1 mem)
  constructor
  · intro bound
    by_cases test : v.2 < limit v.1
    · have bad := fewer (m:=v.1) (i:=v.2) (j:=limit v.1-1) (by omega)
      have tooBig := Nat.lt_of_lt_of_le cert.2 bad
      exact False.elim (Nat.not_lt_of_le bound tooBig)
    omega
  intro ok
  exact Nat.le_trans (fewer ok) (Nat.le_of_eq cert.1)

theorem countNine : top.length = 9 := by
  have eq : top = ratings.filter (fun v => decide (limit v.1 ≤ v.2)) := by
    apply List.filter_congr
    intro v hv
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,decide_eq_true_eq]; exact frontier v hv)
  rw [eq]
  decide +kernel

theorem comparePrinted : ComparePrinted := by
  have here : panel printed := panelMem.mp (by decide +kernel)
  have chosen := earnsRate here
  have three := rankAt here
  rw [show rank (rate printed) = 3 by decide +kernel] at three
  rw [show rate printed = (2,38) by decide +kernel] at chosen
  have few := selectedNine
  rw [countNine] at few
  have all := Profiles.choose upright lettersNd 3
  rw [show combinations upright.length 3 = 455 by decide +kernel] at all
  exact ⟨all,here,chosen,three,few⟩

end Zodiac.Intervals
