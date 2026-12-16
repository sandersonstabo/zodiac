import Zodiac.Exchanges.Action

namespace Zodiac.Exchanges

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}
open Alternatives

variable {z : Word} {m : Shape}

theorem remap (h : invariant m r t) (s : witness k extend x) : witness (k ∘ swapSign r t) extend x := by
  obtain ⟨_,_,_,fixed,perm,_⟩ := h
  have eq (c : Char) (hc : c ∈ z13) : (k ∘ swapSign r t) c = k c := by
    rw [Function.comp_apply,fixed c (List.mem_append_left _ hc)]
  refine ⟨?_,?_,makesRun ?_,(List.map_congr_left eq).trans s.2.2.2⟩
  · intro c hc
    have into : z13 ++ z32 ⊆ distinctSigns := by decide +kernel
    have out : distinctSigns ⊆ z13 ++ z32 := by decide +kernel
    exact s.1 _ (out (perm.subset (List.mem_map_of_mem (into hc))))
  · intro a ha b hb e
    rw [eq a ha,eq b hb] at e
    exact s.2.1 _ ha _ hb e
  unfold holdsStart
  simp only [Function.comp_apply,fixed 'C' (by decide +kernel),fixed 'A' (by decide +kernel),
    fixed 'L' (by decide +kernel),fixed 'N' (by decide +kernel),fixed 'P' (by decide +kernel),
    fixed '0' (by decide +kernel),fixed 'W' (by decide +kernel),fixed 'K' (by decide +kernel)]
  exact Inverse.starts s

theorem keepBlock (e : (blockSigns u i).map l = blockSigns u i) (h : Terms.position (z32.map k) u i) :
    Terms.position (z32.map (k ∘ l)) u i := by
  refine ⟨h.1,?_⟩
  rw [← List.map_drop,← List.map_take,← List.map_map]
  unfold blockSigns at e
  rw [e,List.map_take,List.map_drop]
  exact h.2

theorem keepWords (h : invariant m r t) (a : has (z32.map k) m) :
    has (z32.map (k ∘ swapSign r t)) m :=
  ⟨keepBlock h.2.2.2.2.2.1 a.1,keepBlock h.2.2.2.2.2.2.1 a.2⟩

def precise (k : Key Char) (p : SizeProfile) :=
  ∀ d ∈ pairs, let a := k (atPos z32 d.1)
              ((interval d.1 d.2).map k).count a = p a

theorem cyclesFrom (spec : precise k p) : cycles p (z32.map k) := by
  intro d hd
  have gap := spec d hd
  obtain ⟨hi,hj,lt,_⟩ := Inverse.instances _ hd
  dsimp only at gap ⊢
  have cat : z32.take d.2 = z32.take d.1 ++ interval d.1 d.2 := by
    have all := List.take_append_drop d.1 (z32.take d.2)
    rw [List.take_take,Nat.min_eq_left (by omega)] at all
    exact all.symm
  rw [onBoard hi,← List.map_take,← List.map_take,cat,List.map_append,List.count_append,gap]

theorem uniqueGap (h : (distinctSigns.map k).count (k 'O') ≤ 1) :
    ((interval 5 13).map k).count (k 'O') = 1 := by
  have sub : (interval 5 13).Sublist distinctSigns := by decide +kernel
  have lo : k 'O' ∈ (interval 5 13).map k := List.mem_map_of_mem (by decide +kernel)
  exact Nat.le_antisymm (Nat.le_trans ((sub.map k).count_le _) h) (List.count_pos_iff.mpr lo)

end Zodiac.Exchanges
