import Zodiac.Counting.Edges

namespace Zodiac.Counting

open Misprint Completion Rotation

variable {p : Placement} {g k : Key Char} {e : Extra} {alphabet w : Word}

theorem markRules :
    (∀ m ∈ (board p e).pinned, g m.1 = m.2) ↔
      (g 'A' = 'A' ∧ g 'M' = 'N' ∧ g '[' = 'U' ∧ g 'z' = 'R' ∧ (p.2 ≠ 23 → g 'E' = 'L')) ∧
      (∀ t ∈ words p, g (clean p t.1) = t.2) ∧ Supply g p e := by
  simp only [board,List.forall_mem_append,List.forall_mem_map]
  by_cases last : p.2 = 23 <;> simp [anchors,Supply,last,and_assoc]

theorem repeatRules (ok : possible p) :
    (∀ a ∈ doubles p, g a ∉ exclude p) ↔
      (Stream p g 'D').Nodup ∧ (p.2 = 23 → (Stream p g 'L').Nodup) := by
  rw [nodupIff ok,nodupIff ok]
  by_cases last : p.2 = 23
  · simp [exclude,last,forall_and]
  · simp [exclude,last]

theorem valueRules (ok : possible p) :
    (∀ x ∈ printed p, g x ∈ alphabet ∧ (g x = 'E' ↔ x = '0')) ↔
    (∀ x ∈ printed p, g x ∈ alphabet) ∧
      (∀ i ∈ long, g (clean p i) = 'E' ↔ i = 17+p.2) := by
  have eq := (doubleTable _ (survivor ok)).2.2
  constructor
  · intro h
    exact ⟨fun _ hx => (h _ hx).1,
      fun i hi => (h _ (List.mem_map_of_mem hi)).2.trans (eq _ hi)⟩
  · rintro ⟨upper,only⟩ x hx
    refine ⟨upper x hx,?_⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact (only _ hi).trans (eq _ hi).symm

theorem standardIff (ok : possible p) :
    (board p e).Solves alphabet g ↔ Standard p e alphabet g := by
  constructor
  · intro sol
    obtain ⟨⟨a,m,u,r,l⟩,words,extra⟩ := markRules.mp sol.pins
    obtain ⟨valid,only⟩ := (valueRules ok).mp sol.values
    obtain ⟨d,ell⟩ := (repeatRules ok).mp sol.rule
    have spare : (Stream p g 'F').Nodup ∨ (Stream p g 'M').Nodup := by
      rw [nodupIff ok,nodupIff ok]
      exact sol.spare
    exact ⟨⟨words,a,m,u,r,l,only,(edgesIff ok).mp sol.arcs,d,ell,spare⟩,extra,valid⟩
  · rintro ⟨t,extra,valid⟩
    refine ⟨(valueRules ok).mpr ⟨valid,t.only⟩,markRules.mpr ⟨⟨t.anchorA,t.anchorN,t.anchorU,
      t.anchorR,t.anchorL⟩,t.words,extra⟩,(repeatRules ok).mpr ⟨t.d,t.l⟩,
      (edgesIff ok).mpr t.follows,?_⟩
    have spare := t.either
    rw [nodupIff ok,nodupIff ok] at spare
    exact spare

theorem basisSize (ok : possible p) (h : (board p e).Valid alphabet) :
    Size (Basis p e alphabet) (Count p e alphabet) := by
  apply (Board.countExact h).transport
  intro v
  unfold Basis Draw
  simp only [standardIff ok]
  rfl

end Zodiac.Counting
