import Zodiac.Framed.Classification
import Zodiac.Framed.Sizes

namespace Zodiac.Framed

open Rotation Clues Partial Separators Plan

set_option synthInstance.maxSize 4096
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def begin (w : Reading) (a : Char) := ('R',a) :: material w earliest

theorem front : z32.getD 14 ' ' = 'R' := by decide +kernel

theorem fixedTail : (tail 14).tail = extra earliest := by decide +kernel

theorem cycleFor : ∀ a ∈ alphabet, a ≠ 'D' → a ≠ 'I' →
    ∀ s ∈ subsets ['E','N','z','K'], 'N' ∉ s →
      certify ('R' :: (s ++ fiber (guide earliest) a)) := by decide +kernel

theorem newCycle {w : Reading} (cap : inputs w ⊆ alphabet) (ok : Base w)
    (use : Early w) {a : Char} (ha : a ∈ alphabet) (hd : a ≠ 'D')
    (hi : a ≠ 'I') (hn : a ≠ w.n) : Compatible (begin w a) := by
  intro b
  by_cases same : a = b
  · subst b
    have absent : 'N' ∉ fiber (marks w) a := by
      simp [fiber_iff,marks,hn]
    have eq : fiber (begin w a) a = 'R' :: (fiber (marks w) a ++ fiber (guide earliest) a) := by
      simp [fiber,signs,begin,material]
    rw [eq]
    exact certified (cycleFor a ha hd hi _ (inGroup w a) absent)
  · have eq : fiber (begin w a) b = fiber (material w earliest) b := by
      simp [begin,signs,fiber,same]
    rw [eq]
    exact compatible (t := earliest) cap ok use b

theorem initialLetters : InitialLetters := by
  intro w cap a
  constructor
  · rintro ⟨f,valid,agrees,h⟩
    have hit : FitsAt w 1 14 := by
      refine ⟨f,valid,(deletions _ _ _).mpr ⟨(tail 14).tail,?_,by simp,agrees⟩⟩
      exact List.tail_sublist _
    obtain ⟨ok,early⟩ := (earliestIff cap).mp hit
    obtain ⟨d,i,_⟩ := fixedLetters valid.2.2.2.1
    have n := (reads valid).2.1
    refine ⟨ok,early,?_⟩
    rw [front] at h
    rw [← h,← d,← i,← n]
    exact ⟨valid.2.2.1 _ (by decide +kernel) (by decide) (by decide),
           clash valid.1 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
           clash valid.1 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
           clash valid.1 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · rintro ⟨ok,use,ha,hd,hi,hn⟩
    have form : signs (begin w a) = 'R' :: (['E','N','z','K'] ++ signs (guide earliest)) := by
      simp [begin,signs,material,marks]
    have nd : (signs (begin w a)).Nodup := by rw [form]; decide +kernel
    have covers : z13 ⊆ signs (begin w a) := by rw [form]; decide +kernel
    have size : (begin w a).length ≤ 23 := by
      have eq : (begin w a).length = 5 + (guide earliest).length := by
        simp [begin,material,marks]
        omega
      rw [eq]
      decide +kernel
    obtain ⟨f,valid,hit,fresh⟩ :=
      (criterion _ nd covers size).mpr (newCycle cap ok use ha hd hi hn)
    have right : Matches f (material w earliest) := fun p hp => hit p (List.mem_cons_of_mem _ hp)
    have first : f 'R' = a := hit ('R',a) (List.mem_cons_self ..)
    have rest : ∀ c, c ∉ signs (material w earliest) → f c ∈ alphabet := by
      intro c absent
      by_cases cR : c = 'R'
      · simpa [cR,first] using ha
      · exact fresh c (by simp [begin,signs] at absent ⊢; simp [cR,absent])
    refine ⟨f,carries cap valid right rest,?_,by rw [front,first]⟩
    rw [fixedTail]
    intro p hp
    exact right p (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_append_right _ hp))))

def startsWith (c : Char) := alphabet.filter (fun a => a != 'D' && a != 'I' && a != c)

theorem distribution : ∀ c ∈ alphabet, c ≠ 'D' →
    (startsWith c).length = if c = 'I' then 24 else 23 := by decide +kernel

theorem initialCount : InitialCount := by
  intro w cap ok early
  have hn : w.n ∈ alphabet := cap (by simp [inputs])
  have nd : w.n ≠ 'D' := fun h => ok.1 (h ▸ (show 'D' ∈ "RADNS".toList by decide))
  have alpha : alphabet.Nodup := by decide +kernel
  refine ⟨startsWith w.n,List.filter_sublist.nodup alpha,distribution w.n hn nd,?_⟩
  intro a
  rw [initialLetters w cap a]
  simp [startsWith,ok,early]
  grind

end Zodiac.Framed
