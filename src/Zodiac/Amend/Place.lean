import Zodiac.Amend.Rotation

namespace Zodiac.Amend

open Rotation Runs Counting Window Inverse Terms Projection
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 58000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

namespace Form

variable {u : Form} {q d : Char} {i₁ i₂ : Nat} {hasH : Bool}

def reads (u : Form) (k : Key Char) (extend : Bool) (q b : Char) (i r t : Nat) :=
  ∀ d, position (u.assemble k extend q d) angle r ∧
    position (u.assemble k extend q d) (distance.set i b) t

theorem complete (h : u.ready pad extend k q i₁ i₂ hasH)
    (hi : i < distance.length) (m : b ∈ Partial.alphabet) (ne : b ≠ atPos distance i)
    (non : Terms.apart angle distance r t) (prints : u.reads k extend q b i r t) :
    replaceAt pad extend false i (z13.map k) := by
  obtain ⟨d,ok⟩ := find h.1
  obtain ⟨left,right⟩ := prints d
  exact ⟨hi,b,m,ne,_,r,t,simultaneousForm h ok,left,right,
    by change Terms.apart angle (distance.set i b) r t;unfold Terms.apart;rw [List.length_set];exact non⟩

theorem front (b : base pad extend k) : k 'A' = 'L' ∨ k 'A' = 'O' ∨ k 'A' = 'S' := by
  have a : k 'A' ∈ ['L','O','S'] := b.2
  simpa using a

theorem hiddenAt (b : base pad extend k) (a : Char) :
    hidden k a = 0 ∨ hidden k a = 1 := by
  have nd : [k '[',k 'M'].Nodup := by
    have ne : k '[' ≠ k 'M' := fun eq =>
      (by decide +kernel : '[' ≠ 'M') (simpleOf b.1.2.1 _ (by decide +kernel) _ (by decide +kernel) eq)
    simp [ne]
  rw [hidden,nd.count]
  split <;> simp

theorem zeroOrOne (b : base pad extend k) (a : Char) (m : k 'M' = a ∨ k '[' = a) :
    hidden k a = 1 ∧ a ∉ root k := by
  have hit : 0 < hidden k a := List.count_pos_iff.mpr (by simp;grind)
  have atMost := List.nodup_iff_count.mp b.1.2.1 a
  have eq : signs.map k = root k ++ [k 'M',k '['] := rfl
  rw [eq,List.count_append,(show [k 'M',k '['].count a = hidden k a from
    (List.Perm.swap _ _ _).count_eq _)] at atMost
  exact ⟨by omega,fun h => by have := List.count_pos_iff.mpr h;omega⟩

theorem distinctRoot (a : Char) (no : a ∉ root k) : k 'A' ≠ a :=
  fun e => no (by rw [← e];exact .head _)

theorem loneExists (b : base pad extend k)
    (extra : (k 'M' = 'H' ∧ k '[' = 'N') ∨ (k 'E' = 'H' ∧ k 'z' = 'S')) :
    ∃ q ∈ lone pad, q ∉ signs.map k := by
  apply Classical.byContradiction
  intro bad
  have inside (a : Char) (m : a ∈ "CGMV".toList) : a ∈ [k 'K',k 'E',k 'z',k 'M',k '['] := by
    have yes : ∀ a ∈ "CGMV".toList, a ∈ lone pad ∧ a ∉ multiple := by cases pad <;> decide +kernel
    have seen : a ∈ signs.map k := Classical.byContradiction fun no => bad ⟨_,(yes a m).1,no⟩
    have sub : [k 'A',k 'N',k '0'] ⊆ multiple :=
      List.Subset.trans (show (signs.map k).take 3 ⊆ (signs.map k).take (leadingCount extend)
        from List.take_subset_take_left _ (by cases extend <;> decide +kernel)) b.1.2.2.2
    change a ∈ [k 'A',k 'N',k '0'] ++ [k 'K',k 'E',k 'z',k 'M',k '['] at seen
    exact (List.mem_append.mp seen).resolve_left fun h => (yes a m).2 (sub h)
  have never : ∀ a ∈ "CGMV".toList, a ≠ 'H' ∧ a ≠ 'N' ∧ a ≠ 'S' := by decide +kernel
  have nd : "CGMV".toList.Nodup := by decide +kernel
  rcases extra with pair|pair
  · have sub : "CGMV".toList ⊆ [k 'K',k 'E',k 'z'] := by
      intro a m
      have used := inside a m
      have := never a m
      simp at *
      grind
    exact (by decide +kernel : ¬4 ≤ 3) (nd.length_le_of_subset sub)
  have sub : "CGMV".toList ⊆ [k 'K',k 'M',k '['] := by
    intro a m
    have used := inside a m
    have := never a m
    simp at *
    grind
  exact (by decide +kernel : ¬4 ≤ 3) (nd.length_le_of_subset sub)

end Form

end Zodiac.Amend
