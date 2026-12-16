import Zodiac.Conjunction.Line

namespace Zodiac.Conjunction

open Rotation Runs Counting Window Inverse Terms
open Projection (finalSign extras)
open Alternatives (partialKey visible contains records kept)

set_option maxRecDepth 8192
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char}

theorem cuts (k : Key Char) (form : Option Char) (last : Char) :
    let line := build k form last
    line.take 25 = beginning k form ++ afterM form ∧
    line.take 31 = beginning k form ++ afterM form ++ [k 'A',k 'E',k 'N',k 'z',k '0',last] ∧
    line.take 13 = beginning k form ++ (afterM form).take 3 := by
  cases form <;> exact ⟨rfl,rfl,rfl⟩

def quality (p : SizeProfile) (form : Option Char) := p 'O' = 4 ∧ p (anchor form) = 1

theorem qualityAssured (pad : Bool) : ∀ f ∈ menu pad,
    quality (small pad) f ∧ quality (large pad) f ∧
    anchor f ∉ common pad f ∧ anchor f ≠ 'O' ∧ 'E' ≠ anchor f ∧ center f ≠ 'O' ∧
    center f ≠ anchor f ∧ (afterM f).count 'O' = 0 ∧ ((afterM f).take 3).count (anchor f) = 0 := by
  cases pad <;> unfold quality <;> decide +kernel

theorem cyclic (m : form ∈ menu pad) (h : matchesKey pad extend form k)
    (pb : b ∈ reserve) (p : SizeProfile) (q : quality p form) :
    cycles p (reading k form extend b) := by
  have a : k 'A' = 'O' := by cases form <;> exact h.2.1
  have ne (s : Char) (mem : s ∈ z13) (away : s ≠ 'A') : k s ≠ 'O' :=
    fun same => away (simpleOf h.1.2.1 s mem 'A' (by decide +kernel) (same.trans a.symm))
  obtain ⟨_,_,bad,d,e,t,u,zero,tail⟩ := qualityAssured pad form m
  have off (s : Char) (mem : s ∈ signs) : k s ≠ anchor form :=
    fun same => bad (h.1.2.2.1 (List.mem_map.mpr ⟨s,mem,same⟩))
  have br := ne '[' (by decide +kernel) (by decide +kernel)
  have mm := ne 'M' (by decide +kernel) (by decide +kernel)
  have last : finalSign k extend b ≠ 'O' := by
    cases extend
    · exact fun (eq : b = 'O') => (by decide +kernel : 'O' ∉ reserve) (eq ▸ pb)
    exact ne 'K' (by decide +kernel) (by decide +kernel)
  have beginCount : (beginning k form).count 'O' = 4 := by
    simp [beginning,a,d,t,br,mm]
  have fin : [k 'A',k 'E',k 'N',k 'z',k '0',finalSign k extend b].count 'O' = 1 := by
    simp [a,last,ne 'E' (by decide +kernel) (by decide +kernel),ne 'N' (by decide +kernel) (by decide +kernel),
      ne 'z' (by decide +kernel) (by decide +kernel),ne '0' (by decide +kernel) (by decide +kernel)]
  have anc : (beginning k form).count (anchor form) = 1 := by
    simp [beginning,a,e,Ne.symm d,u,off '[' (by decide +kernel),off 'M' (by decide +kernel)]
  obtain ⟨first,second,third⟩ := cuts k form (finalSign k extend b)
  intro pair mem
  simp only [Inverse.pairs,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · change 0+p (k 'A') = ((build k form (finalSign k extend b)).take 25).count (k 'A')
    rw [first,List.count_append,a,zero,beginCount,q.1]
  · change [k 'A'].count 'O' + p 'O' = ((build k form (finalSign k extend b)).take 31).count 'O'
    rw [second,List.count_append,List.count_append,zero,beginCount,fin,q.1,a]
    rfl
  change [k 'A','O','O','E','E'].count (anchor form) + p (anchor form) =
    ((build k form (finalSign k extend b)).take 13).count (anchor form)
  rw [third,List.count_append,anc,tail,q.2,a]
  simp [e,Ne.symm d]

end Zodiac.Conjunction
