import Zodiac.Placement.Extension

namespace Zodiac.Placement

open Rotation Clues Counting

set_option maxRecDepth 12000
set_option maxHeartbeats 15000000

def offsets : List Offset := (List.range 20).flatMap fun i => (List.range (20-i)).map (i,·)

theorem distinct : offsets.Nodup := by decide +kernel

theorem fits_iff {a b : Word} (total : a.length + b.length = 13) (p : Offset) :
    p ∈ offsets ↔ Fits a b p := by
  obtain ⟨i,g⟩ := p
  have size : z32.length = 32 := by decide +kernel
  simp [offsets,Fits,size]
  omega

theorem omitted {a b : Word} (ha : 'Z' ∉ a) (hb : 'Z' ∉ b)
    (p : Offset) (r : Mark) (hr : r ∈ evidence a b p) : r.2 ≠ 'Z' := by
  obtain ⟨s,d⟩ := r
  change d ≠ 'Z'
  rintro rfl
  rcases List.mem_append.mp hr with h|h
  · exact ha (List.of_mem_zip h).2
  · exact hb (List.of_mem_zip h).2

def independent (a b : Word) :=
  offsets.filter fun p => decide (Independent (evidence a b p))

theorem sharp (a b : Word) (len : a.length + b.length = 13)
    (ha : 'Z' ∉ a) (hb : 'Z' ∉ b) (n : Nat) (steps : (independent a b).length = n) : Sharp a b n := by
  have proved := fun p => criterion a b p (omitted ha hb p)
  refine ⟨⟨independent a b, List.filter_sublist.nodup distinct,steps,?_⟩,fun p => (proved p).1⟩
  intro p
  rw [(proved p).2,← fits_iff len]
  simp [independent]

theorem census : Census := by
  constructor <;> apply sharp <;> decide +kernel

theorem extend {a b : Word} {n : Nat} (k : Key Char) (h : Sharp a b n) (pos : 0 < n) :
    ∃ j : Key Char, (∀ c ∈ z13, j c = k c) ∧ Units j a b := by
  obtain ⟨⟨ls,_,hl,mem⟩,_⟩ := h
  obtain ⟨⟨i,g⟩,hp⟩ := List.exists_mem_of_length_pos (hl.symm ▸ pos : 0 < ls.length)
  obtain ⟨fits,j,agree,reads⟩ := (mem _).mp hp k
  exact ⟨j,agree,i,g,fits,reads⟩

theorem both : Both := by
  intro k a b h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact extend k census.1 (by decide)
  · exact extend k census.2 (by decide)

end Zodiac.Placement
