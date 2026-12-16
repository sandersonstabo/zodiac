import Zodiac.Repairs.Bounds

namespace Zodiac.Repairs

open Rotation Clues Interior Partial

def extra := "AINS".toList
def spent (k : Key Char) (w : Word) := w.filter (fun x => (repeated.map k).contains x)

theorem splitTotal (k : Key Char) :
    ceiling k = (spent k labels).length + (spent k extra).length := by
  have perm : (radians ++ inches).Perm (labels ++ extra) := by decide +kernel
  have eq := (perm.filter (fun x => (repeated.map k).contains x)).length_eq
  simpa [ceiling,total,spent] using eq

theorem limited (k : Key Char) : (spent k labels).length ≤ 4 ∧ (spent k extra).length ≤ 4 := by
  have nodup : (spent k labels).Nodup :=
    (by decide +kernel : labels.Nodup).sublist List.filter_sublist
  have sub : spent k labels ⊆ repeated.map k := by
    intro a ha
    exact List.contains_iff_mem.mp (List.mem_filter.mp ha).2
  have h := nodup.length_le_of_subset sub
  rw [List.length_map] at h
  exact ⟨h,List.length_filter_le _ _⟩

theorem maximum (k : Key Char) : ceiling k ≤ 8 := by
  rw [splitTotal]
  exact Nat.add_le_add (limited k).1 (limited k).2

theorem saturated : Saturated := by
  intro k
  have both := limited k
  have length : extra.length = 4 := rfl
  rw [splitTotal]
  constructor
  · intro h
    have eq : spent k extra = extra := List.Sublist.eq_of_length List.filter_sublist (by omega)
    intro a ha
    exact List.contains_iff_mem.mp (List.filter_eq_self.mp eq a ha)
  intro sub
  have right : spent k extra = extra :=
    List.filter_eq_self.mpr fun _ ha => List.contains_iff_mem.mpr (sub ha)
  have take : extra ⊆ spent k labels := by
    intro a ha
    exact List.mem_filter.mpr ⟨(by decide +kernel : extra ⊆ labels) ha,List.contains_iff_mem.mpr (sub ha)⟩
  have lower := (by decide +kernel : extra.Nodup).length_le_of_subset take
  rw [right]
  omega

theorem interval : Interval := by
  intro k ext
  exact ⟨fun _ h => lower h,build ext,upper ext,maximum k⟩

theorem coincident {k : Key Char} (clear : ∀ i ∈ "ANM".toList, k i ∉ labels) :
    ceiling k = floor k := by
  unfold ceiling floor total
  congr 1
  apply List.filter_congr
  intro a ha
  have inLabels : a ∈ labels := (by decide +kernel : radians ++ inches ⊆ labels) ha
  have diff (j : Char) (hj : j ∈ "ANM".toList) : a ≠ k j :=
    fun h => clear _ hj (h ▸ inLabels)
  have eq : Interior.repeated = ['A','N','0','M'] := rfl
  have left := diff 'A' (by decide +kernel)
  have mid := diff 'N' (by decide +kernel)
  have last := diff 'M' (by decide +kernel)
  rw [Bool.eq_iff_iff]
  simp [eq, left, mid, last]

theorem circle : Circle := by
  intro k ext clear
  refine ⟨fun _ hj => lower hj,?_⟩
  rw [← coincident clear]
  exact upper ext

end Zodiac.Repairs
