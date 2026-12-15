import Zodiac.Framed.Cycles
import Zodiac.Partial.Deletions

namespace Zodiac.Framed

open Rotation Clues Partial Separators Plan

set_option synthInstance.maxSize 4096
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def boundary : Plan → Mask
  | lastC => [('z','C')]
  | lastH => [('E','N'),('z','H')]
  | lastE => [('E','C'),('z','E')]
  | _ => []

def claims (t : Plan) := extra t ++ boundary t

def kept (t : Plan) := (tail (offset t)).filter (fun p => (claims t).contains p)

theorem costs : ∀ t ∈ plans, (kept t).length = (tail (offset t)).length - price t := by
  decide +kernel

theorem sufficient {w : Reading} {t : Plan} (h : Applies w t) : claims t ⊆ material w t := by
  have boundaryOK : boundary t ⊆ marks w := by
    cases t <;> simp [Applies,LastC,LastH,LastE,boundary,marks,List.subset_def] at * <;> grind
  intro p hp
  rcases List.mem_append.mp hp with e | b
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ e)))
  · exact List.mem_append_left _ (boundaryOK b)

theorem affordable {f : Key Char} {w : Reading} {t : Plan} (agree : Matches f (material w t))
    (h : Applies w t) : mismatches f (tail (offset t)) ≤ price t := by
  apply (deletions _ _ _).mpr
  refine ⟨kept t,List.filter_sublist,costs t (plan_mem t),?_⟩
  intro p hp
  have known : p ∈ claims t := by simpa using (List.mem_filter.mp hp).2
  exact agree p (sufficient h known)

theorem layout : ∀ t ∈ plans,
    (['E','N','z','K'] ++ signs (guide t)).Nodup ∧
    z13 ⊆ (['E','N','z','K'] ++ signs (guide t)) ∧
    4 + (guide t).length ≤ 23 ∧
    ∀ p ∈ guide t, p.1 ≠ '0' → p.1 ≠ 'O' → p.2 ∈ alphabet := by decide +kernel

theorem realize {w : Reading} {t : Plan} (cap : inputs w ⊆ alphabet)
    (ok : Base w) (use : Applies w t) : Realized (material w t) := by
  obtain ⟨nodup,covered,size,_⟩ := layout t (plan_mem t)
  have eq : signs (material w t) = ['E','N','z','K'] ++ signs (guide t) := by
    rw [material,signs,List.map_append]
    rfl
  apply (criterion _ (eq.symm ▸ nodup) (eq.symm ▸ covered) ?_).mpr
  · exact compatible cap ok use
  · rw [material,List.length_append]
    exact size

theorem carries {w : Reading} {t : Plan} {f : Key Char} (cap : inputs w ⊆ alphabet)
    (valid : Cycling f) (right : Matches f (material w t))
    (rest : ∀ c, c ∉ signs (material w t) → f c ∈ alphabet) : Carries f w := by
  have known (p : Mark) (hp : p ∈ marks w) := right p (List.mem_append_left _ hp)
  have required (p : Mark) (hp : p ∈ guide t) := right p (List.mem_append_right _ hp)
  have zero : f '0' = ' ' := required ('0',' ') (by simp [guide])
  have letter : f 'O' = '_' := required ('O','_') (by simp [guide])
  have frameOK : Matches f frame := by
    intro p hp
    exact required p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hp)))
  have caps : signLetters f := by
    intro c _ h0 hO
    by_cases seen : c ∈ signs (material w t)
    · obtain ⟨a,ha⟩ := sign_iff.mp seen
      have actual : f c = a := right (c,a) ha
      rw [actual]
      rcases List.mem_append.mp ha with oldMark | newMark
      · exact cap (show a ∈ values (marks w) from value_iff.mpr ⟨c,oldMark⟩)
      · exact (layout _ (plan_mem t)).2.2.2 (c,a) newMark h0 hO
    · exact rest c seen
  refine ⟨valid,?_,caps,frameOK,?_⟩
  · intro c hc
    by_cases h0 : c = '0'
    · subst c
      simp [zero]
    by_cases hO : c = 'O'
    · subst c
      simp [letter]
    have alpha := caps c hc h0 hO
    have distinct : ∀ a ∈ alphabet, a ≠ ' ' ∧ a ≠ '_' := by decide +kernel
    simp [h0,hO,(distinct _ alpha).1,(distinct _ alpha).2]
  · obtain ⟨hd,hi,ha⟩ := fixedLetters frameOK
    have e : f 'E' = w.e := known ('E',w.e) (by simp [marks])
    have n : f 'N' = w.n := known ('N',w.n) (by simp [marks])
    have z : f 'z' = w.z := known ('z',w.z) (by simp [marks])
    have k : f 'K' = w.k := known ('K',w.k) (by simp [marks])
    rw [ten]
    simp [word,hd,hi,ha,e,n,z,k]

theorem carried {w : Reading} {t : Plan} (cap : inputs w ⊆ alphabet)
    (ok : Base w) (use : Applies w t) : FitsAt w (price t) (offset t) := by
  obtain ⟨f,valid,right,rest⟩ := realize cap ok use
  exact ⟨f,carries cap valid right rest,affordable right use⟩

end Zodiac.Framed
