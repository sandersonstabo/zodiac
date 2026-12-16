import Zodiac.Pruning.Bounds
import Zodiac.Pruning.Exact
import Zodiac.Covering.Screen

namespace Zodiac.Pruning

open Rotation Turns Covering Partial

theorem includes (p : Spot) : z13 ⊆ fixed p ∧ fixed p ⊆ z13 ++ z32 := by
  refine ⟨List.subset_append_left _ _,?_⟩
  intro c hc
  rcases List.mem_append.mp hc with short|unit
  · exact List.mem_append_left _ short
  exact (by decide +kernel : Catalog.glyphs ⊆ z13 ++ z32) (signs_bound p unit)

theorem bound {w : Schedule} {p : Spot} (h : Assigned w (fixed p)) : w.deck.length ≤ 22 := by
  have sub : w.deck ⊆ z13.eraseDups ++ signs (pins p) := by
    intro c hc
    rcases List.mem_append.mp (h.2.2.2.1 hc) with short|unit
    · exact List.mem_append_left _ (List.mem_eraseDups.mpr short)
    exact List.mem_append_right _ unit
  have le := h.2.2.1.length_le_of_subset sub
  simp only [signs,pins,List.length_append,List.length_map,List.length_zip,
    show z13.eraseDups.length = 8 by decide +kernel,
    show "RADIANS".toList.length = 7 by decide +kernel,
    show "INCHES".toList.length = 6 by decide +kernel] at le
  omega

theorem order (w u : Schedule) (f g : Schedule → Char → Word → Nat)
    (h : ∀ a, ∀ t ∈ [z13,z32], f w a t ≤ g u a t) : both f w ≤ both g u := by
  unfold both
  generalize alphabet = l
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (Nat.add_le_add (h a _ (by simp)) (h a _ (by simp))) ih

theorem prices (w : Schedule) (a : Char) (t : Word) :
    cost w charge a t = breaks w a t ∧ cost w id a t = skips w a t := by
  simp [cost,penalty,breaks,skips,charges]

theorem feasible : Feasible := by
  intro p k b n
  constructor
  · rintro ⟨u,hu,eq,br,sk⟩
    obtain ⟨w,hw,key,le⟩ := necessary u hu _ (includes p).1 (includes p).2
    refine ⟨w,hw,key.symm ▸ eq,Nat.le_trans (order _ _ _ breaks ?_) br,
      Nat.le_trans (order _ _ _ skips ?_) sk⟩
    · intro a t ht
      rw [← (prices u a t).1]
      exact le charge chargeLaw a t ht
    intro a t ht
    rw [← (prices u a t).2]
    exact le id ⟨fun _ _ x => x,fun _ _ => Nat.le_refl _⟩ a t ht
  rintro ⟨w,hw,eq,br,sk⟩
  obtain ⟨u,hu,key,same⟩ := completion w _ hw (bound hw)
  refine ⟨u,hu,fun c hc => (key _ hc).trans (eq _ hc),
    Nat.le_trans (order _ _ breaks _ ?_) br,Nat.le_trans (order _ _ skips _ ?_) sk⟩
  · intro a t ht
    rw [← (prices u a t).1]
    exact Nat.le_of_eq (same charge rfl a t ht)
  intro a t ht
  rw [← (prices u a t).2]
  exact Nat.le_of_eq (same id rfl a t ht)

end Zodiac.Pruning
