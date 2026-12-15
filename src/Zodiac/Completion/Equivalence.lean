import Zodiac.Completion.Left
import Zodiac.Completion.Necessary

namespace Zodiac.Completion

open Misprint Rotation

variable {p : Placement} {a n u v : Char} {k g : Key Char}

set_option maxHeartbeats 1800000

theorem cycles (t : Test p g) (left : Left p g k a n u v) (l : Char) :
    Common (project k l (short.map (draft p a n u v))) (project k l (long.map (draft p a n u v))) := by
  rw [rightMap left.pair.ready]
  have x : short.map (draft p a n u v) = ['A','E',u,'z','0','K','0','M','0','[',v,a,n] := by rfl
  rw [x]
  by_cases mem : l ∈ ['A','L','F','R','E','D','N','U','M']
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp [project,left.keyA,left.keyM,left.keyZ,left.keyU,left.keyZero,left.keyFirst,
      left.keyLast,left.pair.ready.ell,left.pair.ready.delta,left.pair.eff,left.pair.em]
    · exact left.cycleA
    · exact left.cycleL
    · exact left.pair.cycleF
    · exact left.cycleZ
    · exact left.cycleE
    · exact left.cycleD
    · exact left.cycleN
    · exact left.cycleU
    · exact left.pair.cycleM
  · have empty : project k l ['A','E',u,'z','0','K','0','M','0','[',v,a,n] = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro s hs
      have miss : k s ≠ l := by
        intro eq
        apply mem
        rw [← eq]
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
        rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        all_goals simp [left.keyA,left.keyM,left.keyZ,left.keyU,left.keyZero,left.keyFirst,
          left.keyLast,left.pair.ready.ell,left.pair.ready.delta,left.pair.eff,left.pair.em]
      simp [miss]
    rw [empty]
    exact emptyStart (t.follows l)

theorem realizedDraft (ok : possible p) (t : Test p g) (left : Left p g k a n u v) :
    Realized p (draft p a n u v) k ∧ Agrees p g (draft p a n u v) k := by
  let f := draft p a n u v
  have aligned : Agrees p g f k := fun i hi =>
    (congrArg k (rightDraft i hi)).trans (left.pair.ready.preserve i hi)
  have correct : Correct f k p := by
    refine ⟨?_,cycles t left⟩
    intro s hs
    rcases List.mem_append.mp hs with l|r
    · exact readName left _ l
    · have rwds := t.words _ r
      rw [spell] at r
      exact (aligned _ (inBounds (permitted ok) _ r)).trans rwds
  exact ⟨⟨correct,limited ok left.pair.kept correct⟩,aligned⟩

theorem sufficient (ok : possible p) (t : Test p g) : Achievable p g := by
  obtain ⟨k,a,n,u,v,left⟩ := makeLeft ok t
  exact ⟨_,k,realizedDraft ok t left⟩

theorem characterization : Characterization := fun _ ok _ => ⟨necessaryTest ok,sufficient ok⟩

end Zodiac.Completion
