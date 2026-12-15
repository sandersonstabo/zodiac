import Zodiac.Spelling.Window
import Zodiac.Placement.Bounds

namespace Zodiac.Spelling.Example

open Rotation Clues Placement

def survives (w : String) (p : Choice) := ∀ q ∈ p.mask, penalty w q = 0

instance (w : String) (p : Choice) : Decidable (survives w p) := by
  unfold survives
  infer_instance

theorem remains {w : String} {p : Choice} {k : Key Char} (valid : Cycling k)
    (text : z13.map k = w.toList) (fit : Matches k p.mask) : survives w p := by
  rintro ⟨i,a⟩ hi
  have mem : i ∈ z32 := by
    rcases List.mem_append.mp hi with h | h
    · exact List.mem_of_mem_drop (List.of_mem_zip h).1
    exact List.mem_of_mem_drop (List.of_mem_zip h).1
  have low := term valid text (i,a) (List.mem_append_right _ mem)
  rw [ite_eq_left (fit _ hi)] at low
  exact Nat.eq_zero_of_le_zero low

set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

theorem long : ∀ p ∈ trials,
    (survives "EEFFOCOROTFER" p → p = target) ∧ ¬survives "EEHFOCOROTHER" p := by decide +kernel

theorem required {p : Choice} {w r : Word} (hw : w ∈ windows) (hp : p ∈ trials) (h : Fits w p r) :
    w = source ∧ p = target ∧ r = printed := by
  obtain ⟨k,valid,rfl,cost,fit⟩ := h
  obtain ⟨fromSource,text⟩ := short hw cost
  obtain ⟨survivor,forbid⟩ := long p hp
  rcases text with text | text
  · exact ⟨fromSource,survivor (remains valid text fit),text⟩
  exact False.elim (forbid (remains valid text fit))

end Zodiac.Spelling.Example
