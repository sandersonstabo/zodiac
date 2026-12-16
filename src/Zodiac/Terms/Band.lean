import Zodiac.Terms.Statements

namespace Zodiac.Terms

open Rotation Runs Counting Window Inverse
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}

def band (extend : Bool) (s : Char) : Word :=
  if s ∈ ['C','A'] then long else if s ∈ ['9','O'] then lone true ++ long else
    if s ∈ bonus extend then multiple else Partial.alphabet

def tests (extend : Bool) (w : Word) (i : Nat) :=
  ∀ j ∈ List.range w.length, atPos w j ∈ band extend (atPos z32 (i+j))

instance (extend : Bool) (w : Word) (i : Nat) : Decidable (tests extend w i) := by
  unfold tests
  infer_instance

def locations (extend : Bool) (w : Word) : List Nat :=
  (List.range 33).filter (fun i => decide (i+w.length ≤ 32 ∧ tests extend w i))

theorem markSet {r : Bool} (h : pick pad v r a) : a ∈ lone true ++ long := by
  rcases h with ⟨s,_⟩|⟨s,_⟩
  · have sub : lone pad ⊆ lone true := by cases pad <;> decide +kernel
    exact List.mem_append.mpr (.inl (sub s))
  exact List.mem_append.mpr (.inr s)

theorem bands (h : witness k extend x) (one : fits k (small pad)) (two : fits k (large pad))
    (s : Char) (mem : s ∈ z32) : k s ∈ band extend s := by
  have main := Inverse.starts h
  obtain ⟨start,o,n,_⟩ := pins h one two
  have first : k 'A' ∈ long := start (.head _)
  unfold band
  split
  · rename_i yes
    simp only [List.mem_cons,List.not_mem_nil,or_false] at yes
    rcases yes with rfl|rfl
    · rw [main.1]
      exact first
    exact first
  split
  · rename_i yes
    simp only [List.mem_cons,List.not_mem_nil,or_false] at yes
    rcases yes with rfl|rfl
    · rcases n with c|c
      · exact List.mem_append.mpr (.inr (start c))
      exact markSet c
    exact markSet o
  split
  · rename_i yes
    have b := (needed h h one two).2.2.2
    obtain ⟨_,l,p,extra⟩ := main
    cases extend
    · change s ∈ ['L','P'] at yes
      change [k 'A',k 'N',k '0'] ⊆ multiple at b
      simp only [List.mem_cons,List.not_mem_nil,or_false] at yes
      rcases yes with rfl|rfl
      · rw [l]; exact b (by simp)
      rw [p]; exact b (by simp)
    change s ∈ ['L','P','W'] at yes
    change [k 'A',k 'N',k '0',k 'K'] ⊆ multiple at b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at yes
    rcases yes with rfl|rfl|rfl
    · rw [l]; exact b (by simp)
    · rw [p]; exact b (by simp)
    rw [extra rfl]; exact b (by simp)
  exact h.1 _ (List.mem_append.mpr (.inr mem))

theorem relative (h : position y w i) (len : y.length = 32) (hj : j < w.length) :
    atPos y (i+j) = atPos w j := by
  have hb := h.1
  have idx : j < ((y.drop i).take w.length).length := by rw [h.2]; exact hj
  calc
    atPos y (i+j) = atPos ((y.drop i).take w.length) j := by
      rw [Inverse.atIndex (by omega),Inverse.atIndex idx,List.getElem_take,List.getElem_drop]
    _ = _ := by rw [h.2]

theorem locate (s : simultaneous pad extend x y) (h : position y w i) :
    i ∈ locations extend w := by
  obtain ⟨k,b,rfl,one,two⟩ := s
  have inside := h.1
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨inside,?_⟩⟩
  intro j hj
  have next := List.mem_range.mp hj
  have valid : i+j < z32.length := by change i+j < 32; omega
  rw [← relative h (markOrder k).1 next,aligned valid,Inverse.atIndex valid]
  exact bands b one two _ (List.getElem_mem valid)

end Zodiac.Terms
