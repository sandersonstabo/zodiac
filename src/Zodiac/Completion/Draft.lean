import Zodiac.Completion.Key

namespace Zodiac.Completion

open Misprint Rotation

def draft (p : Placement) (a n u v : Char) : Copy := fun i =>
  if i ≤ 13 then
    match i with
    | 1 => 'A'
    | 2 => 'E'
    | 3 => u
    | 4 => 'z'
    | 5 | 7 | 9 => '0'
    | 6 => 'K'
    | 8 => 'M'
    | 10 => '['
    | 11 => v
    | 12 => a
    | _ => n
  else clean p i

variable {p : Placement} {a n u v : Char} {k g : Key Char}

theorem rightDraft (i : Nat) (hi : i ∈ long) : draft p a n u v i = clean p i := by
  have bound := mem_long.mp hi
  exact ite_eq_right (by omega)

theorem rightMap (ready : Ready p g k) (c : Char) :
    project k c (long.map (draft p a n u v)) = Stream p g c := by
  rw [List.map_congr_left (fun i hi => rightDraft i hi)]
  unfold Stream project
  apply List.filter_congr
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  simp [ready.preserve _ hi]

theorem limited (ok : possible p) (held : u = 'N' ∨ v = 'N') (h : Correct (draft p a n u v) k p) :
    (mistakes (draft p a n u v)).length = 4 := by
  let f := draft p a n u v
  let extra := if u = 'N' then 11 else 3
  have sub : mistakes f ⊆ [12,13,extra,17+p.2] := by
    intro i hi
    obtain ⟨m,d⟩ := List.mem_filter.mp hi
    have ne := bne_iff_ne.mp d
    rcases List.mem_append.mp m with left|right
    · have bound := mem_short.mp left
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      have facts : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
          i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
      rcases facts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact False.elim (ne rfl) | simp [extra]
      · change u ≠ 'N' at ne
        simp [ne]
      · change v ≠ 'N' at ne
        simp [held.resolve_right ne]
    · have eq : i = 17+p.2 := Classical.byContradiction fun no =>
        ne ((rightDraft i right).trans (ite_eq_right no))
      simp [eq]
  have nd : (mistakes f).Nodup := List.filter_sublist.nodup (by decide : (short ++ long).Nodup)
  exact Nat.le_antisymm (nd.length_le_of_subset sub) (minimum h (permitted ok))

end Zodiac.Completion
