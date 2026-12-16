import Zodiac.Marginal.Spare

namespace Zodiac.Marginal.Coincidence

open Rotation Counting

def sharedKey (v : PairChoice) : Key Char
  | 'C' => v.key 'A'
  | 'L' => v.key 'N'
  | 'P' => v.key '0'
  | x => v.key x

theorem unchanged (v : PairChoice) : ∀ x ∈ z13, sharedKey v x = v.key x := by
  intro x hx
  have sub : z13 ⊆ ['A','E','N','z','0','K','M','['] := by decide +kernel
  have h := sub hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem extra (k : Key Char) (v : PairChoice)
    (h : ∀ x ∈ z13, k x = v.key x) (eq : overlap k) :
    fixed.map k = short.map v.key ++ triples v := by
  obtain ⟨a,b,c⟩ := locations.2.2.2.2 k |>.mp eq
  have sub : short ⊆ z13 := by decide +kernel
  have first : short.map k = short.map v.key := List.map_congr_left fun x hx => h x (sub hx)
  rw [fixed,List.map_append,first]
  change _ ++ [k 'C',k 'L',k 'P'] = _
  rw [← a,← b,← c,h 'A' (by decide +kernel),h 'N' (by decide +kernel),h '0' (by decide +kernel)]
  rfl

theorem capacity (c : Stock) (hc : adequate c) (v : PairChoice) (hv : injective v)
    (k : Key Char) (h : ∀ x ∈ z13, k x = v.key x) (eq : overlap k) :
    room c fixed k ↔ triples v ⊆ eligible c := by
  have distinct : (short.map v.key).Nodup := (keyIff v).mp hv.1
  have included : triples v ⊆ short.map v.key := by
    change [v.right.b,v.right.a,v.left.b] ⊆
      [v.right.b,v.e,v.right.a,v.left.a,v.left.b,v.left.c,v.right.c,v.hook]
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil] at *
    grind
  have letters : short.map v.key ⊆ Partial.alphabet := by
    have sub : short ⊆ z13 := by decide +kernel
    have whole : z13.map v.key = v.plain := rfl
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    apply hv.2
    rw [← whole]
    exact List.mem_map.mpr ⟨x,sub hx,rfl⟩
  have nd : (triples v).Nodup :=
    ndMap (f := v.key) (xs := ['A','N','0']) (by decide +kernel)
      (fun a ha b hb => hv.1 a ((show ['A','N','0'] ⊆ z13 by decide +kernel) ha)
        b ((show ['A','N','0'] ⊆ z13 by decide +kernel) hb))
  rw [room,extra k v h eq]
  constructor
  · intro ok a ha
    have bound := ok.2 a
    rw [List.count_append,distinct.count_of_mem (included ha),nd.count_of_mem ha] at bound
    exact List.mem_filter.mpr ⟨letters (included ha),decide_eq_true bound⟩
  · intro ok
    constructor
    · intro a ha
      exact letters ((List.mem_append.mp ha).elim id (fun h => included h))
    · intro a
      rw [List.count_append]
      by_cases seen : a ∈ triples v
      · rw [distinct.count_of_mem (included seen),nd.count_of_mem seen]
        exact of_decide_eq_true (List.mem_filter.mp (ok seen)).2
      rw [List.count_eq_zero_of_not_mem seen,Nat.add_zero]
      by_cases present : a ∈ short.map v.key
      · rw [distinct.count_of_mem present]
        exact hc.2 a (letters present)
      rw [List.count_eq_zero_of_not_mem present]
      exact Nat.zero_le _

theorem equivalence : Equivalence := by
  intro c hc v hv
  constructor
  · rintro ⟨k,h,eq,ok⟩
    apply (capacity c hc v hv k h eq).mp
    have qualified := ok.1
    rw [board,List.map_append] at qualified
    refine ⟨fun _ hx => qualified (List.mem_append_left _ hx),?_⟩
    intro a
    have enough := ok.2 a
    rw [board,List.map_append,List.count_append] at enough
    exact Nat.le_trans (Nat.le_add_right _ _) enough
  · intro good
    have aligns : overlap (sharedKey v) := (locations.2.2.2.2 _).mpr ⟨rfl,rfl,rfl⟩
    have fit := (capacity c hc v hv _ (unchanged v) aligns).mpr good
    have size : board.length ≤ total c := by rw [locations.2.1]; exact hc.1
    obtain ⟨l,agree,ok⟩ := extension c fixed tail locations.1 size _ fit
    have sub : z13 ⊆ fixed := by decide +kernel
    refine ⟨l,fun x hx => (agree x (sub hx)).trans (unchanged v x hx),?_,ok⟩
    apply (locations.2.2.2.2 _).mpr
    rw [agree 'A' (by decide +kernel),agree 'N' (by decide +kernel),agree '0' (by decide +kernel),
        agree 'C' (by decide +kernel),agree 'L' (by decide +kernel),agree 'P' (by decide +kernel)]
    exact ⟨rfl,rfl,rfl⟩

end Zodiac.Marginal.Coincidence
