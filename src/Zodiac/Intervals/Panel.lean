import Zodiac.Intervals.Comparison
import Zodiac.Intervals.Sweep

namespace Zodiac.Intervals

open Counting Profiles

def chooseList : Cells → Nat → List Cells
  | _,0 => [[]]
  | [],_+1 => []
  | j::js,n+1 => chooseList js (n+1) ++ (chooseList js n).map (j::·)

theorem chosen {xs ys : Cells} {n : Nat} : ys ∈ chooseList xs n ↔ Pick xs n ys := by
  induction xs generalizing n ys with
  | nil =>
    cases n <;> simp +contextual [chooseList,Pick]
  | cons a xs ih =>
    cases n with
    | zero => simp +contextual [chooseList,Pick]
    | succ n =>
      rw [chooseList,List.mem_append,List.mem_map]
      simp only [ih,Pick]
      constructor
      · rintro (⟨sub,h⟩|⟨zs,⟨sub,h⟩,rfl⟩)
        · exact ⟨sub.cons a,h⟩
        exact ⟨sub.cons_cons a,by simp [h]⟩
      rintro ⟨sub,h⟩
      rcases List.sublist_cons_iff.mp sub with small|⟨zs,rfl,g⟩
      · exact .inl ⟨small,h⟩
      exact .inr ⟨zs,⟨g,by simpa using h⟩,rfl⟩

theorem chooseUnique (xs : Cells) (nd : xs.Nodup) (n : Nat) : (chooseList xs n).Nodup := by
  induction xs generalizing n with
  | nil => cases n <;> simp [chooseList]
  | cons a xs ih =>
    cases n with
    | zero => simp [chooseList]
    | succ n =>
      obtain ⟨fresh,d⟩ := List.nodup_cons.mp nd
      rw [chooseList,List.nodup_append]
      refine ⟨ih d _,ndMap (ih d n) (by simp),?_⟩
      rintro x hx _ hy rfl
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact fresh ((chosen.mp hx).1.subset (by simp))

def panels := chooseList upright 3

theorem panelMem {s : Cells} : s ∈ panels ↔ panel s := chosen

theorem lettersNd : upright.Nodup := (List.nodup_range.filter _).filter _

theorem panelsNd : panels.Nodup := chooseUnique _ lettersNd _

theorem expandedNd {s : Cells} (h : panel s) : (expandSites s).Nodup := by
  have hook : 7 ∉ upright := by decide +kernel
  have cross : 28 ∉ upright := by decide +kernel
  have hx : 7 ∉ s := fun he => hook (h.1.subset he)
  have hy : 28 ∉ s := fun he => cross (h.1.subset he)
  simp [expandSites,hx,hy,h.1.nodup lettersNd]

def samples : List Location := [(8,18),(0,10),(18,0),(9,19)]

set_option maxHeartbeats 10000000 in
theorem maxTwo {s : Cells} (h : panel s) : ¬guarantee (expandSites s) 3 := by
  have valid : samples.all (fun p => (longer.contains p)) = true := by decide +kernel
  have tests : panels.all (fun xs =>
      samples.any (fun p => decide (coverage (expandSites xs) p ≤ 2))) = true := by decide +kernel
  obtain ⟨p,m,x⟩ := List.any_eq_true.mp (List.all_eq_true.mp tests s (panelMem.mpr h))
  have small := of_decide_eq_true x
  have mem : p ∈ longer := by simpa using (List.all_eq_true.mp valid p m)
  intro full
  have big := full p ((inWindows _ _ _).mp mem)
  omega

end Zodiac.Intervals
