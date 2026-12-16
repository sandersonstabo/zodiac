import Zodiac.Runs.Reservation

namespace Zodiac.Runs

open Rotation

variable {k : Key Char} {w v : Word}

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 2048

theorem closedWheel (nd : w.Nodup) (h : Fragment w v) (loop : ¬ v.Nodup) :
    0 < w.length ∧ w ⊆ v := by
  have pos : 0 < w.length := by
    by_cases empty : v = []
    · exact (loop (empty ▸ List.nodup_nil)).elim
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ empty
    exact List.length_pos_of_mem (mem_fragment h ha)
  obtain ⟨_,_,p⟩ := Slots.phaseOf pos h
  have big : ¬ v.length ≤ w.length := fun le => loop (Slots.shortWord nd p le)
  exact ⟨pos,Slots.covers pos p (by omega)⟩

theorem dualRepeat (abc : alphabetic k) (one : fullFit k early) (two : fullFit k late)
    (letter : k 'N' = 'L') (c : Char) (hc : c ∈ ['C','O']) : k c ∈ reserved := by
  have mem : c ∈ z13 ++ z32 := by
    simp at hc
    rcases hc with rfl|rfl <;> decide +kernel
  have loop : ¬ (project k (k c) z32).Nodup := by
    intro nd
    have bad : (retain [c,c] (project k (k c) z32)).Nodup := nd.sublist List.filter_sublist
    rw [prune rfl rfl] at bad
    have seen : ∀ a ∈ ['C','O'], ¬ (retain [a,a] z32).Nodup := by decide +kernel
    exact seen _ hc bad
  obtain ⟨u,nu,lu,_,hu⟩ := one (k c)
  obtain ⟨v,nv,lv,_,hv⟩ := two (k c)
  obtain ⟨pu,su⟩ := closedWheel nu hu loop
  obtain ⟨-,sv⟩ := closedWheel nv hv loop
  have p := nu.length_le_of_subset (fun _ h => mem_fragment hv (su h))
  have q := nv.length_le_of_subset (fun _ h => mem_fragment hu (sv h))
  have tab : ∀ x ∈ Partial.alphabet, 0 < early x → early x = late x → x ∈ reserved ∨ x = 'L' := by
    decide +kernel
  rcases tab _ (abc c mem) (by omega) (by omega) with m|m
  · exact m
  have equal : k 'N' = 'L' → False := by
    intro letter
    have forbid : ∀ a ∈ ['C','O'], forbidden 'N' a := by decide +kernel
    exact prevent (fitCycling one) mem (forbid _ hc) (letter.trans m.symm)
  exact (equal letter).elim

theorem freeFrom (cy : Cycling k) (c : Char) (hc : c ∈ ['C','O']) :
    k c ∉ [k 'A',k '0',k 'M',k 'E',k 'z'] := by
  have table : ∀ a ∈ ['C','O'], ∀ b ∈ ['A','0','M','E','z'],
      forbidden a b ∨ forbidden b a := by decide +kernel
  have left : c ∈ z13 ++ z32 := by
    simp at hc
    rcases hc with rfl|rfl <;> decide +kernel
  have never (b : Char) (hb : b ∈ ['A','0','M','E','z']) : k c ≠ k b := by
    have all : ∀ d ∈ ['A','0','M','E','z'], d ∈ z13 ++ z32 := by decide +kernel
    rcases table _ hc b hb with h|h
    · exact prevent cy (all _ hb) h
    exact Ne.symm (prevent cy left h)
  simp [never 'A' (by simp),never '0' (by simp),never 'M' (by simp),
    never 'E' (by simp),never 'z' (by simp)]

theorem necessaryFixed {x : Word} (h : constantKey x) : retained x := by
  obtain ⟨k,a,one,two⟩ := h
  have lock := implication a a one two
  obtain ⟨t,p,eq⟩ := expression lock
  refine ⟨_,_,_,t,p,?_,eq.trans a.2.1⟩
  rintro ⟨ne,e,z⟩
  have cy := fitCycling one
  have diff : k 'C' ≠ k 'O' := Ne.symm (prevent cy (by decide +kernel) (by decide +kernel))
  have n := freeFrom cy 'C' (by simp)
  have o := freeFrom cy 'O' (by simp)
  have le := (choice.mp p.1).2
  have lz := (choice.mp p.2.1).2
  let distinct := [k 'C',k 'O',k 'E',k 'z',k 'A',k '0',k 'M']
  have nd : distinct.Nodup := by
    have baseND := t.1
    simp [triple] at le lz baseND
    simp at n o
    simp [distinct]
    grind
  have subset : singles ⊆ reserved := by decide +kernel
  have ub : distinct ⊆ reserved := by
    have c := dualRepeat a.1 one two lock.1 'C' (by simp)
    have b := dualRepeat a.1 one two lock.1 'O' (by simp)
    have m := List.Subset.trans t.2 subset
    intro d hd
    change d ∈ _ :: _ :: _ :: _ :: triple (k 'A',k '0',k 'M') at hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl|rfl|rfl|rfl|rest
    · exact c
    · exact b
    · exact e
    · exact z
    exact m rest
  have impossible : 7 ≤ 6 := nd.length_le_of_subset ub
  omega

end Zodiac.Runs
