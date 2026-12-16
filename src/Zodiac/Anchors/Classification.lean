import Zodiac.Anchors.Interior

namespace Zodiac.Anchors

open Rotation Clues Interior Partial Counting

theorem right (x : Char) (hx : x ∈ completions) : Attained x 'R' 3 := by
  have cert : ∀ v ∈ completions, under (extended v) (span v 'R') ≤ 2 := by decide +kernel
  obtain ⟨⟨ok,mem,_,large⟩,_⟩ := all _ hx
  obtain ⟨k,cyc,known,_⟩ := realize ok
  exact ⟨k,cyc,first,mem,Nat.add_le_add (Nat.le_trans (cost known _) (cert _ hx))
    (Nat.le_trans (cost known _) large)⟩

theorem left (x : Char) (hx : x ∈ second) : Attained x 'I' 3 := by
  obtain ⟨k,cyc,marks,e,_,small,large⟩ := materialize x hx 'F' (by decide +kernel)
  have eq : k '[' = 'I' := marks ('[','I') (by decide +kernel)
  refine ⟨k,cyc,later 13,by decide +kernel,?_⟩
  rw [total]
  simp [miss,e,eq]
  omega

theorem changeLast {x y : Char} {n : Nat} (h : Attained x y n) (u : Char) :
    Attained x u (n+1) := by
  obtain ⟨k,hk,m,hm,c⟩ := h
  refine ⟨k,hk,m,hm,?_⟩
  rw [total] at c ⊢
  have lim : miss k '[' u ≤ 1 := by unfold miss; split <;> decide
  omega

theorem changeFirst {x y : Char} {n : Nat} (h : Attained x y n) (u : Char) :
    Attained u y (n+1) := by
  obtain ⟨k,hk,m,hm,c⟩ := h
  refine ⟨k,hk,m,hm,?_⟩
  rw [total] at c ⊢
  have lim : miss k 'E' u ≤ 1 := by unfold miss; split <;> decide
  omega

theorem near {x y : Char} (hx : x ∈ alphabet) (hy : y ∈ alphabet) (good : x ∉ ['M','O']) :
    Attained x y 4 := by
  by_cases h : y = 'O'
  · have targets : ∀ i ∈ alphabet, i ∉ ['M','O'] → i ∈ completions ∨ i ∈ second :=
      by decide +kernel
    rcases targets x hx good with a | b
    · exact changeLast (right x a) y
    exact changeLast (left x b) y
  exact standard hx hy good h

theorem upper {x y : Char} (hx : x ∈ alphabet) (hy : y ∈ alphabet) :
    Attained x y (best x y) := by
  unfold best
  split
  next h =>
    rcases h with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · exact right _ a
    exact left _ a
  split
  · exact changeFirst (near (x := 'B') (by decide +kernel) hy (by decide +kernel)) x
  next no =>
    by_cases good : x ∈ ['M','O']
    · have h : y ∈ ['I','R'] := Decidable.byContradiction (fun bad => no ⟨good,bad⟩)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl
      · exact changeFirst (left 'B' (by decide +kernel)) x
      exact changeFirst (right 'B' (by decide +kernel)) x
    exact near hx hy good

theorem classification : Classification := by
  intro x hx y hy n
  refine ⟨floor hx,?_⟩
  intro e
  obtain ⟨k,hk,m,hm,c⟩ := upper hx hy
  exact ⟨k,hk,m,hm,Nat.le_trans c e⟩

def fills := alphabet.flatMap fun x => alphabet.map (x,·)

theorem unique : fills.Nodup := by
  have nd : alphabet.Nodup := by decide +kernel
  apply List.pairwise_flatMap.mpr
  refine ⟨fun x _ => ndMap nd (by simp),?_⟩
  apply List.Pairwise.imp_of_mem _ nd
  intro x _ y _ diff a ha b hb eq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  exact diff (Prod.mk.inj eq).1

theorem measure (t n : Nat)
    (count : (fills.filter (fun p => best p.1 p.2 == t)).length = n) :
    Size (fun p : Char × Char => p.1 ∈ alphabet ∧ p.2 ∈ alphabet ∧ best p.1 p.2 = t) n := by
  refine ⟨_,List.filter_sublist.nodup unique,count,?_⟩
  rintro ⟨x,y⟩
  simp [fills,and_assoc]

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem spectrum : Spectrum :=
  ⟨measure 3 44 (by decide +kernel),measure 4 584 (by decide +kernel),measure 5 48 (by decide +kernel)⟩

end Zodiac.Anchors
