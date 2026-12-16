import Zodiac.Ends.Chain
import Zodiac.Ends.Proof

namespace Zodiac.Ends

open Rotation Marginal Counting

theorem structureSwap (s t : Word) (h : t ∈ swaps s) :
    ∃ x y : Char, ∃ a b : Word, s = a ++ x::y::b ∧ t = a ++ y::x::b := by
  induction s using swaps.induct generalizing t with
  | case1 x y rest ih =>
    rw [swaps,List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨x,y,[],rest,rfl,rfl⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    obtain ⟨u,v,a,b,k,rfl⟩ := ih w hw
    exact ⟨u,v,x::a,b,congrArg (x::·) k,rfl⟩
  | case2 => simp [swaps] at h

theorem includeSwap (x y : Char) (a b : Word) :
    a ++ y::x::b ∈ swaps (a ++ x::y::b) := by
  induction a with
  | nil => exact List.mem_cons_self
  | cons c cs ih =>
    have h (s t : Word) (h : t ∈ swaps s) : c::t ∈ swaps (c::s) := by
      cases s with
      | nil => simp [swaps] at h
      | cons l ls => exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨t,h,rfl⟩))
    exact h _ _ ih

theorem exchanges : Exchanges := by
  intro s t
  rw [near,List.mem_cons]
  refine or_congr Iff.rfl ⟨structureSwap s t,?_⟩
  rintro ⟨x,y,a,b,rfl,rfl⟩
  exact includeSwap x y a b

def inserts (c : Char) : Word → List Word
  | [] => [[c]]
  | a::s => (c::a::s)::(inserts c s).map (a::·)

theorem reinsert (c : Char) (s : Word) (h : c ∈ s) : s ∈ inserts c (s.erase c) := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    by_cases hc : a = c
    · subst a
      rw [List.erase_cons_head]
      cases s <;> simp [inserts]
    rw [List.erase_cons_tail (by simpa using hc),inserts,List.mem_cons]
    exact .inr (List.mem_map.mpr ⟨s,ih ((List.mem_cons.mp h).resolve_left (Ne.symm hc)),rfl⟩)

theorem total {s : Word} (h : legal s) : initial ⊆ s := by
  intro c hc
  apply Classical.byContradiction
  intro h0
  have n := (List.nodup_cons.mpr ⟨h0,h.2.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨hc,h.1⟩)
  rw [List.length_cons,h.2.2,distances.1] at n
  exact (by decide +kernel : ¬9 ≤ "AENz0KM[".toList.length) n

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

theorem stripped {s : Word} (h : legal s) : (s.erase '[').erase '0' = project s before := by
  rw [(h.2.1.erase _).erase_eq_filter,h.2.1.erase_eq_filter,List.filter_filter]
  have facts : ∀ c ∈ initial, ((c != '0') && (c != '[')) = before.contains c := by decide +kernel
  exact List.filter_congr fun c hc => facts c (h.1 hc)

theorem chronology : Chronology := by
  unfold Chronology
  decide +kernel

end Zodiac.Ends
