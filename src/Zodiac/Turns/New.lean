import Zodiac.Turns.Statements
import Zodiac.Anchors.Ordinary

namespace Zodiac.Turns

open Rotation Clues Partial Covering

def extra (p : Spot) (a : Char) :=
  ((pins p).filterMap fun q => if q.1 ∉ z13 ∧ q.2 = a then some q.1 else none).eraseDups

def Nonempty (p : Spot) (a : Char) :=
  1 ≤ (extra p a).length ∧ (extra p a).Nodup ∧ extra p a ⊆ z32

instance (p : Spot) (a : Char) : Decidable (Nonempty p a) := by
  unfold Nonempty
  infer_instance

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem checked : ∀ p ∈ Anchors.viableSpots, Nonempty p 'A' ∧ Nonempty p 'N' ∧
    (('[','I') ∈ pins p ∨ 2 ≤ (extra p 'A').length) := by decide +kernel

theorem fresh {w : Schedule} {x y : Char} {p : Spot} (h : Exact w x y p) :
    Nonempty p 'A' ∧ Nonempty p 'N' ∧ (y ≠ 'I' → 2 ≤ (extra p 'A').length) := by
  have mem := (Anchors.possible p).mp ⟨x,y,h.2.1,w.key,h.2.2⟩
  obtain ⟨a,b,c⟩ := checked p mem
  refine ⟨a,b,?_⟩
  intro off
  rcases c with hook | many
  · have old : w.key '[' = y := h.2.2.1 ('[',y) (by simp [Anchors.span])
    have new : w.key '[' = 'I' := h.2.2.2 ('[','I') hook
    exact (off (old.symm.trans new)).elim
  exact many

theorem enlarge {w : Schedule} {a : Char} {p : Spot} (cover : CoversAll w)
    (matched : Matches w.key (pins p))
    (info : Nonempty p a) (unique : (project w.key a z13).eraseDups.Nodup) :
    (project w.key a z13).eraseDups.length + (extra p a).length ≤ (wheel w a).length := by
  have new (c : Char) (hc : c ∈ extra p a) : c ∉ z13 ∧ w.key c = a := by
    obtain ⟨q,hq,eq⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hc)
    split at eq
    next ok =>
      obtain rfl := Option.some.inj eq
      exact ⟨ok.1,(matched q hq).trans ok.2⟩
    simp at eq
  rw [←List.length_append]
  apply List.Nodup.length_le_of_subset
  · apply List.nodup_append.mpr
    refine ⟨unique,info.2.1,?_⟩
    rintro i old _ hi rfl
    exact (new i hi).1 (List.mem_filter.mp (List.mem_eraseDups.mp old)).1
  intro c hc
  apply List.mem_filter.mpr
  rcases List.mem_append.mp hc with old | added
  · obtain ⟨mem,eq⟩ := List.mem_filter.mp (List.mem_eraseDups.mp old)
    exact ⟨cover.2.2.1 (List.mem_append_left _ mem),eq⟩
  exact ⟨cover.2.2.1 (List.mem_append_right _ (info.2.2 added)),decide_eq_true (new _ added).2⟩

theorem extend {w : Schedule} {x y a : Char} {p : Spot} (h : Exact w x y p)
    (info : Nonempty p a) (unique : (project w.key a z13).eraseDups.Nodup) :
    (project w.key a z13).eraseDups.length + (extra p a).length ≤ (wheel w a).length :=
  enlarge h.1 h.2.2.2 info unique

end Zodiac.Turns
