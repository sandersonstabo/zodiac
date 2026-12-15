import Zodiac.Partial.Lookup

namespace Zodiac.Partial

open Rotation Clues

def fallback (u v w : Char) : Key Char := fun c => if c = 'C' then u else if c = 'O' then v else w

def fill (m : Mask) (u v w : Char) : Key Char :=
  fun c => (m.lookup c).getD (fallback u v w c)

variable {m : Mask} {a u v w : Char}

theorem marked (unique : (signs m).Nodup) : Matches (fill m u v w) m := by
  rintro ⟨c,b⟩ present
  simp [fill,(found unique).mpr present]

theorem unused {c : Char} (h : c ∉ signs m) : fill m u v w c = fallback u v w c := by
  simp [fill,not_found.mpr h]

theorem old (unique : (signs m).Nodup) (p : Free m u) (q : Free m v) (r : Free m w)
    (ha : a ∈ values m) (xs : Word) :
    project (fill m u v w) a xs = retain (fiber m a) xs := by
  apply List.filter_congr
  intro c _
  by_cases known : c ∈ signs m
  · obtain ⟨b,h⟩ := sign_iff.mp known
    have got := (found unique).mpr h
    simp [fill,got,fiber_iff,← found unique]
  · have missing : (c,a) ∉ m := fun h => known (sign_iff.mpr ⟨a,h⟩)
    have hu : u ≠ a := by rintro rfl; exact p.2 ha
    have hv : v ≠ a := by rintro rfl; exact q.2 ha
    have hw : w ≠ a := by rintro rfl; exact r.2 ha
    simp [unused known,fiber_iff,missing,fallback]
    split <;> grind

def spare (m : Mask) := fun c => !(signs m).contains c

theorem unseen (unique : (signs m).Nodup) (covered : z13 ⊆ signs m) (ha : a ∉ values m) (xs : Word) :
    project (fill m u v w) a xs =
      (xs.filter (fun c => !(z13.contains c) && decide (fallback u v w c = a))).filter (spare m) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro c _
  by_cases known : c ∈ signs m
  · obtain ⟨b,h⟩ := sign_iff.mp known
    have different : b ≠ a := fun eq => ha (value_iff.mpr ⟨c,eq ▸ h⟩)
    simp [fill,(found unique).mpr h,different,spare,known]
  · have missing : c ∉ z13 := fun h => known (covered h)
    simp [unused known,spare,missing,known]

theorem residual (distinct : [u,v,w].Nodup) (a : Char) :
    Common [] (z32.filter (fun c => !(z13.contains c) && decide (fallback u v w c = a))) := by
  obtain ⟨cu,ov,other⟩ := completion_words
  simp at distinct
  by_cases hu : a = u
  · subst a
    refine Eq.mpr (congrArg (Common []) ?_) cu
    apply List.filter_congr
    intro c _
    simp only [fallback,cOnly]
    split <;> grind
  by_cases hv : a = v
  · subst a
    refine Eq.mpr (congrArg (Common []) ?_) ov
    apply List.filter_congr
    intro c _
    simp only [fallback,oOnly]
    split <;> grind
  by_cases hw : a = w
  · subst a
    refine Eq.mpr (congrArg (Common []) ?_) other
    apply List.filter_congr
    intro c _
    simp only [fallback,others]
    split <;> grind
  · have empty : z32.filter (fun c => !(z13.contains c) && decide (fallback u v w c = a)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro c _
      unfold fallback
      split <;> grind
    rw [empty]
    exact ⟨[],by simp,⟨0,[],[],rfl⟩,⟨0,[],[],rfl⟩⟩

end Zodiac.Partial
