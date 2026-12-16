import Zodiac.Copied.Classification
import Zodiac.Window.Anchor

namespace Zodiac.Copied

open Rotation Runs Window Inverse
open Forward (Near clean fill edits)
open Whole (phrase masks guess)
open Exempt (value)

set_option maxRecDepth 32768
set_option maxHeartbeats 90000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {m u v w x y z : Word} {i j n : Nat} {a b c : Char}

variable {q : Choice}

theorem signList (k : Key Char) : simple k ↔ (signs.map k).Nodup := by
  refine ⟨?_,simpleOf⟩
  intro h
  have d : signs.Nodup := by decide +kernel
  rw [List.Nodup,List.pairwise_map]
  exact d.imp_of_mem fun m n g t =>
    g (h _ ((signsSeen _).mp m) _ ((signsSeen _).mp n) t)

theorem distinctRule (g : allowed q) : simple (assignment q) ↔ separate q := by
  have v : ∀ a ∈ 'O'::spare, a ≠ 'W' ∧ a ≠ 'E' ∧ a ≠ 'I' ∧ a ≠ 'T' := by decide +kernel
  have u : ∀ a ∈ spare, a ≠ 'W' ∧ a ≠ 'E' ∧ a ≠ 'I' ∧ a ≠ 'O' ∧ a ≠ 'T' := by decide +kernel
  have r : ∀ a ∈ alternatives, a ≠ 'O' ∧ a ≠ 'T' := by decide +kernel
  have hn := v _ g.1
  have ho := u _ g.2.1
  have hk := r _ g.2.2.1
  have hd := g.2.2.2
  rw [signList]
  change ['W',q.1,q.2.1,q.2.2,'E','I','O','T'].Nodup ↔ _
  simp [separate]
  grind

theorem property (v : z13.map k = z13.map (assignment q)) :
    simple k ↔ simple (assignment q) := by
  rw [signList,signList,List.map_congr_left
    (show ∀ c ∈ signs, k c = assignment q c from fun c h =>
      List.map_inj_left.mp v c ((signsSeen c).mp h))]

end Zodiac.Copied
