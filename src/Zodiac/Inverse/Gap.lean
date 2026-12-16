import Zodiac.Inverse.Spacing

namespace Zodiac.Inverse

open Rotation Runs Counting Window

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {a : Char} {i j n : Nat}

theorem gapTheorem : GapTheorem := by
  intro u v g n short few high distinct members fresh
  have small : u ⊆ g := fun {a} h => (members a).mpr (.inl h)
  have big : v ⊆ g := fun {a} h => (members a).mpr (.inr h)
  constructor
  · rintro ⟨w,nd,rfl,h,j⟩
    refine ⟨distinct.length_le_of_subset ?_,toSteps nd j few⟩
    intro a ha
    rcases (members _).mp ha with one|two
    · exact mem_fragment h one
    exact mem_fragment j two
  rintro ⟨bound,h⟩
  by_cases enough : n ≤ v.length
  · have covered := full h enough big bound
    have initial := tinyInside short (List.Subset.trans small covered)
    have nd := before h
    have size := List.length_take_of_le enough
    refine ⟨_,nd,size,⟨1,?_⟩,?_⟩
    · simpa [copies] using initial
    by_cases pos : 0 < n
    · exact Slots.phaseTo (by omega) (toPeriod h (List.Subset.trans big covered) enough)
    have none : v = [] := by
      have sub := List.Subset.trans big covered
      rw [show n = 0 from by omega] at sub
      cases v with
      | nil => rfl
      | cons a t => simp at sub
    exact ⟨0,by simp [none,copies]⟩
  have nv : v.Nodup := by
    have nd := before h
    rwa [List.take_of_length_le (by omega : v.length ≤ n)] at nd
  let tail := g.filter (fun c => !v.contains c)
  let whole := v ++ tail
  have inside : whole ⊆ g := by
    intro a ha
    rcases List.mem_append.mp ha with a|a
    · exact big a
    exact (List.mem_filter.mp a).1
  have total : g ⊆ whole := by
    intro a ha
    by_cases b : a ∈ v <;> simp [whole,tail,b,ha]
  have unique : whole.Nodup := by
    refine List.nodup_append.mpr ⟨nv,List.filter_sublist.nodup distinct,?_⟩
    rintro a ha _ ht rfl
    simp [tail,ha] at ht
  exact extendOpen unique (fun c hc => fresh _ (inside hc))
    (tinyInside short (List.Subset.trans small total)) List.infix_append_left
    (Nat.le_trans (unique.length_le_of_subset inside) bound) high

end Zodiac.Inverse
