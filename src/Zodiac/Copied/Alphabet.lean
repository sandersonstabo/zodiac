import Zodiac.Copied.Necessary
import Zodiac.Copied.Choices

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

theorem decode (q : Choice) : repaired.map (assignment q) = sentence := rfl

theorem member : phrase sentence := by
  apply Whole.words
  decide +kernel

theorem correction : Near z32 repaired :=
  .keep 'C' (.keep '9' (.keep 'J' (.keep '|' (.keep '#' (.omit 'O' (z32.drop 6))))))

theorem known (h : repaired.map k = sentence) (s : c ∈ repaired) (q : Choice) :
    k c = assignment q c := by
  have t : repaired.map k = repaired.map (assignment q) := h.trans (decode q).symm
  exact List.map_inj_left.mp t c s

theorem observed (q t : Choice) (s : c ∈ repaired) : assignment q c = assignment t c :=
  known (decode q) s t

theorem sites : ∀ c ∈ z13 ++ z32, c ∈ repaired ∨ c = 'N' ∨ c = '0' ∨ c = 'K' := by decide +kernel

theorem determined (h : repaired.map k = sentence) :
    ∀ c ∈ z13 ++ z32, k c = assignment (selected k) c := by
  intro c m
  rcases sites c m with r|rfl|rfl|rfl
  · exact known h r _
  all_goals rfl

def exclusive (a b : Char) :=
  a ≠ b ∧ (List.IsInfix [a,a] (retain [a,b] z13) ∨ List.IsInfix [a,a] (retain [a,b] repaired))

instance (a b : Char) : Decidable (exclusive a b) := by
  unfold exclusive
  infer_instance

theorem different (g : Overlap.joint z13 repaired k) (m : b ∈ z13 ++ repaired)
    (e : exclusive a b) : k a ≠ k b := by
  intro f
  have r := restrictPair g f
  have seen : b ∈ retain [a,b] z13 ∨ b ∈ retain [a,b] repaired := by
    simpa [retain] using m
  exact e.1 (doubled r e.2 seen).symm

theorem conflict (g : Overlap.joint z13 repaired k) (u : b ∈ z13) (v : c ∈ repaired)
    (e : exclusive b c ∨ exclusive c b) : k b ≠ k c := by
  rcases e with h|h
  · exact different g (List.mem_append_right _ v) h
  exact Ne.symm (different g (List.mem_append_left _ u) h)

end Zodiac.Copied
