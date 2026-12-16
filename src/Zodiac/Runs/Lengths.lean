import Zodiac.Runs.Pairs

namespace Zodiac.Runs

open Rotation

variable {α : Type} [DecidableEq α] {k : Key α}

omit [DecidableEq α] in
theorem part {i j n : Nat} (h : run k i j n) (d t : Nat) (small : d + t ≤ n) :
    run k (i+d) (j+d) t := by
  obtain ⟨u,v,p⟩ := h
  refine ⟨by omega,by omega,?_⟩
  intro r hr
  rw [Nat.add_assoc,Nat.add_assoc]
  exact p _ (by omega)

theorem three (valid : Cycling k) {i j : Nat} (h : run k i j 3) : (i,j) ∈ trios := by
  have table : ∀ s ∈ sites, (s.1+1,s.2+1) ∈ sites → s ∈ trios := by decide +kernel
  exact table (i,j) (tight valid (part h 0 2 (by decide))) (tight valid (part h 1 2 (by decide)))

theorem four (valid : Cycling k) {i j : Nat} (h : run k i j 4) :
    (i,j) = (0,7) ∧ starts k := by
  have table : ∀ s ∈ trios, (s.1+1,s.2+1) ∈ trios → s = (0,7) := by decide +kernel
  have pos := table (i,j) (three valid (part h 0 3 (by decide))) (three valid (part h 1 3 (by decide)))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pos
  have same : k 'E' = k 'A' := h.2.2 1 (by decide)
  have tail : k 'z' = k 'f' := h.2.2 3 (by decide)
  have af : k 'A' ≠ k 'f' := prevent valid (by decide +kernel) (by decide +kernel)
  have nf : k 'N' ≠ k 'f' := prevent valid (by decide +kernel) (by decide +kernel)
  have na : k 'N' ≠ k 'A' := prevent valid (by decide +kernel) (by decide +kernel)
  exact ⟨rfl,same.symm,Ne.symm na,fun x => af (x.trans tail),fun x => nf (x.trans tail)⟩

theorem maximum (valid : Cycling k) (i j n : Nat) (h : run k i j n) : n ≤ 4 := by
  by_cases tooLong : 4 < n
  case neg => omega
  have a : i = 0 := (Prod.mk.inj (four valid (part h 0 4 (by omega))).1).1
  have b : i+1 = 0 := (Prod.mk.inj (four valid (part h 1 4 (by omega))).1).1
  omega

def forcedDifferent (i j : Nat) := left i ≠ right j ∧ left i ∈ z13 ∧ right j ∈ z13

theorem onlyPair (valid : Cycling k) (simpleKey : simple k) (i j : Nat) :
    run k i j 2 ↔ (i,j) = (11,8) := by
  constructor
  · intro h
    have table : ∀ s ∈ sites, s = (11,8) ∨ forcedDifferent s.1 s.2 ∨ forcedDifferent (s.1+1) (s.2+1) := by
      unfold forcedDifferent
      decide +kernel
    rcases table _ (tight valid h) with e|u|v
    · exact e
    · exact (u.1 (simpleKey _ u.2.1 _ u.2.2 (h.2.2 0 (by decide)))).elim
    exact (v.1 (simpleKey _ v.2.1 _ v.2.2 (h.2.2 1 (by decide)))).elim
  · intro eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rw [recorded valid,hits,List.mem_filter,decide_eq_true_eq]
    exact ⟨by decide +kernel,rfl,rfl⟩

theorem limits : Limits := by
  intro α inst k valid
  exact ⟨recorded valid,fun _ _ => three valid,fun _ _ => four valid,maximum valid,onlyPair valid⟩

end Zodiac.Runs
