import Zodiac.Turns.Force

namespace Zodiac.Turns

open Rotation Partial Clues Covering

theorem mustStart {w : Schedule} {x y : Char} {p : Spot} (h : Exact w x y p)
    (cost : both skips w ≤ 3) : earlier x y p := by
  have cap := allowance w
  obtain ⟨a,n,_,_,_,_,ifY⟩ := limits w x y p h
  have low : both skips w ≤ 4 := by omega
  rcases restricted (p := p) (x := x) (y := y) ⟨w,h,low⟩ with done | late
  · exact done
  rcases partition h low with diff | last
  · have r := diff.1
    have t := late.1
    omega
  have v := (group h).1
  have u := last.2.2.1
  omega

theorem avoid {w : Schedule} {x y : Char} {p : Spot} (h : Exact w x y p)
    (cost : both skips w ≤ 3) : best x y p := by
  have early := mustStart h cost
  have cap := allowance w
  obtain ⟨a,n,_⟩ := limits w x y p h
  obtain ⟨kA,kE,kN,kz,k0,kK,kM,kh⟩ := known h
  have yI := early.2.1
  have r := early.1
  refine ⟨early,?_,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    refine ⟨?_,?_,?_⟩
    · intro hx
      have firstA : ('O','A') ∈ pins p := by
        unfold pins
        exact List.mem_append_left _ (by rw [r]; decide +kernel)
      have fail := repeatForces h.1 'E' 'O' (kE.trans hx) (by decide +kernel) (z32.take 14)
        ⟨z32.drop 14,(List.take_append_drop ..).symm⟩ (by decide +kernel) (by decide +kernel)
        (h.2.2.2 ('O','A') firstA)
      omega
    · intro hx
      have short : z13 = ['A','E','N','z','0','K','0','M','0','[','N','A','M'] := by decide +kernel
      have len := back (wheel w 'M') 'N'
      have two := distinct (enter h.1 (by decide +kernel) (kE.trans hx))
        (enter h.1 (by decide +kernel) kN) (by decide +kernel)
      have zero : skips w 'M' z13 = 0 := by omega
      simp [skips,project,short,kA,kE,kN,kz,k0,kK,kM,kh,yI,hx,gaps] at zero
      omega
    intro hx
    have extraN := (group h).2.2.1 (kE.trans hx)
    have nonempty := (fresh h).2.1.1
    omega
  intro i hx
  have pair : p = (5,21) := Prod.ext r i
  have s : ('C','S') ∈ pins p := by rw [pair]; decide +kernel
  have fail := repeatForces h.1 'E' 'C' (kE.trans hx) (by decide +kernel) (z32.take 26)
    ⟨z32.drop 26,(List.take_append_drop ..).symm⟩ (by decide +kernel) (by decide +kernel)
    (h.2.2.2 ('C','S') s)
  omega

theorem threeSkips : Three := by
  intro x hx y _ p
  constructor
  · rintro ⟨w,h,cost⟩
    exact avoid h cost
  rintro ⟨early,noAMN,noS⟩
  obtain ⟨w,h,le⟩ := construct hx early
  rw [threshold,ite_eq_left ⟨noAMN,noS⟩] at le
  exact ⟨w,h,le⟩

end Zodiac.Turns
