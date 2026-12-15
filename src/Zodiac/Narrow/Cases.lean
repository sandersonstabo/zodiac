import Zodiac.Narrow.Statements
import Zodiac.Catalog.Cover
import Zodiac.Partial.Criterion

namespace Zodiac.Narrow

open Rotation Catalog Clues Partial

def pin (b n k : Char) : Mask := ('0',b) :: ('N',n) :: ('K',k) :: units

def extra (a : Char) (q r s : Bool) :=
  (if q then ['0'] else []) ++ (if r then ['N'] else []) ++
    (if s then ['K'] else []) ++ fiber units a

def Permit (a : Char) (q r s : Bool) :=
  (q = true → a ∈ spare ∧ r = false ∧ s = false) ∧
  (r = true → a ∈ third) ∧ (s = true → a ∈ sixth)

instance (a : Char) (q r s : Bool) : Decidable (Permit a q r s) := by
  unfold Permit
  infer_instance

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem classes : ∀ a ∈ alphabet, ∀ q r s : Bool,
    Inside (extra a q r s) ↔ Permit a q r s := by decide +kernel

theorem domains : spare ⊆ alphabet ∧ third ⊆ alphabet ∧ sixth ⊆ alphabet ∧ values units ⊆ alphabet :=
  by decide +kernel

theorem layout (b n k : Char) : (signs (pin b n k)).Nodup ∧ z13 ⊆ signs (pin b n k) ∧
    signs (pin b n k) ⊆ glyphs ∧ (pin b n k).length ≤ 23 := by
  simp only [signs,pin,List.map_cons,List.length_cons]
  decide +kernel

theorem upper {b n k : Char} (hb : b ∈ alphabet) (hn : n ∈ alphabet) (hk : k ∈ alphabet) :
    values (pin b n k) ⊆ alphabet := by
  intro l hl
  simp only [pin,values,List.map_cons,List.mem_cons] at hl
  rcases hl with rfl | rfl | rfl | other
  · exact hb
  · exact hn
  · exact hk
  exact domains.2.2.2 other

theorem evaluate (a b n k : Char) :
    fiber (pin b n k) a = extra a (b == a) (n == a) (k == a) := by
  unfold fiber pin extra signs
  simp only [List.filter_cons]
  split <;> split <;> split <;> rfl

theorem fiberSubset (a b n k : Char) : fiber (pin b n k) a ⊆ glyphs := by
  intro i hi
  exact (layout b n k).2.2.1 (sign_iff.mpr ⟨_,fiber_iff.mp hi⟩)

end Zodiac.Narrow
