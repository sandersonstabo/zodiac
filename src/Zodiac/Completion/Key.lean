import Zodiac.Completion.Supply
import Zodiac.Completion.Neighbor

namespace Zodiac.Completion

open Misprint Rotation

variable {p : Placement} {g k : Key Char}

structure Ready (p : Placement) (g k : Key Char) : Prop where
  preserve : ∀ i ∈ long, k (clean p i) = g (clean p i)
  ell : k 'E' = 'L'
  delta : k 'K' = 'D'

def add (p : Placement) (g : Key Char) (main spare : Char) : Key Char := fun c =>
  if c = 'E' then 'L' else if c = 'K' then 'D' else if c = 'N' then main
  else if c = spareSign p then spare else g c

theorem updated (ok : possible p) (t : Test p g) (main spare : Char) :
    Ready p g (add p g main spare) := by
  refine ⟨?_,rfl,rfl⟩
  intro i hi
  obtain ⟨_,_,_,_,_,skip,missing⟩ := facts _ (survivor ok)
  have ne := missing i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
  have uncommon := ((inventoryFacts _ (survivor ok)).2.1 i hi).2
  by_cases he : clean p i = 'E'
  · simp [add,he,t.anchorL (skip i hi he)]
  · simp [add,he,ne.1,ne.2.1,uncommon]

theorem onStream (r : Ready p g k) {a l : Char} (h : a ∈ Stream p g l) : k a = l := by
  obtain ⟨mem,yes⟩ := List.mem_filter.mp h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  exact (r.preserve i hi).trans (of_decide_eq_true yes)

theorem represented {a l : Char} (seen : a ∈ long.map (clean p)) (letter : g a = l) :
    a ∈ Stream p g l := List.mem_filter.mpr ⟨seen,decide_eq_true letter⟩

theorem auxiliary (ok : possible p) (t : Test p g) (main spare : Char) :
    CanUse p g main spare → ∃ a, add p g main spare a = spare ∧ Common [a] (Stream p g spare) ∧
      (Stock p g → a ∈ observed) := by
  intro use
  by_cases empty : Stream p g spare = []
  · have safe : ∀ q ∈ survivors, spareSign q ≠ 'E' ∧ spareSign q ≠ 'K' ∧ spareSign q ≠ 'N' :=
      by decide +kernel
    obtain ⟨a,b,c⟩ := safe _ (survivor ok)
    refine ⟨spareSign p,by simp [add,a,b,c],?_,
      fun stock => (inventoryFacts _ (survivor ok)).1 (use.2 stock empty)⟩
    rw [empty]
    exact Freedom.shortCommon (by simp) (by simp)
  · obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ empty
    exact ⟨a,onStream (updated ok t main spare) ha,oneStart (t.follows _) ha,fun _ => stockOfStream ok ha⟩

structure Pair (p : Placement) (g k : Key Char) (a b : Char) : Prop where
  ready : Ready p g k
  kept : a = 'N' ∨ b = 'N'
  eff : k a = 'F'
  em : k b = 'M'
  cycleF : Common [a] (Stream p g 'F')
  cycleM : Common [b] (Stream p g 'M')
  bound : Stock p g → a ∈ observed ∧ b ∈ observed

theorem pairOf (ok : possible p) (t : Test p g) : ∃ k a b, Pair p g k a b := by
  rcases canUse t with f|m
  · obtain ⟨b,kb,cycle,stock⟩ := auxiliary ok t 'F' 'M' f
    exact ⟨add p g 'F' 'M','N',b,updated ok t _ _,.inl rfl,rfl,kb,
      Freedom.shortCommon (by simp) f.1,cycle,fun h => ⟨by decide,stock h⟩⟩
  · obtain ⟨a,ka,cycle,stock⟩ := auxiliary ok t 'M' 'F' m
    exact ⟨add p g 'M' 'F',a,'N',updated ok t _ _,.inr rfl,ka,rfl,cycle,
      Freedom.shortCommon (by simp) m.1,fun h => ⟨stock h,by decide⟩⟩

end Zodiac.Completion
