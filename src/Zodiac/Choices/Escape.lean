import Zodiac.Covering.Quiet
import Zodiac.Covering.Transfer

namespace Zodiac.Choices

open Rotation Catalog Clues Partial Covering

def three := ['D','H','C']

def permitted (skip : Word) (a : Char) :=
  (if a ∈ three then ['E','z','K'] else []) ++ (if a ∈ skip then [] else ['['])

def cleanPins (p : Spot) := (pins p).eraseDups

def replaces (p : Spot) (skip : Word) :=
  Given (cleanPins p) ∧ (∀ t ∈ cleanPins p, t.1 ∉ inner) ∧
    ∀ a ∈ units, accepts (bits (permitted skip a ++ fiber (cleanPins p) a)) = true

instance (p : Spot) (skip : Word) : Decidable (replaces p skip) := by
  unfold replaces
  infer_instance

theorem special : replaces (1,13) ['D'] ∧ replaces (15,2) ['C','H'] := by decide +kernel

theorem usable {k : Key Char} (good : Sound k) (avoids : Avoids k) (scope : few k ⊆ three)
    {p : Spot} {skip : Word} (check : replaces p skip) (absent : k '[' ∉ skip) : Works k p := by
  obtain ⟨given,clear,inside⟩ := check
  have linked : Supports k (cleanPins p) := by
    refine ⟨fun t ht h => False.elim (clear t ht h),?_⟩
    intro a ha
    obtain ⟨c,hc,sub⟩ := accepts_iff.mp (inside a ha)
    refine ⟨c,hc,?_⟩
    intro i hi
    apply sub
    rcases List.mem_append.mp hi with short|word
    · apply List.mem_append_left
      obtain ⟨mem,eq⟩ := group_iff.mp short
      have out : i ∉ "AN0M".toList := fun e => avoids _ e (eq.symm ▸ ha)
      have split : ∀ x ∈ inner, x ∉ "AN0M".toList → x ∈ ['E','z','K'] ∨ x = '[' := by decide +kernel
      rcases split _ mem out with free|rfl
      · have yes : k i ∈ few k := by
          simp at free
          rcases free with rfl|rfl|rfl <;> simp [few]
        have ok : a ∈ three := eq ▸ scope yes
        exact List.mem_append_left _ (by simpa [ok] using free)
      have ok : a ∉ skip := eq ▸ absent
      exact List.mem_append_right _ (by simp [ok])
    exact List.mem_append_right _ word
  obtain ⟨j,eq,valid,cyclesOk,upper⟩ := realize given good linked
  exact ⟨j,eq,fun t ht => valid t (List.mem_eraseDups.mpr ht),cyclesOk,upper⟩

def extra : List Spot := [(12,19),(17,11),(18,12),(1,13),(15,2)]

theorem replaceOne {k : Key Char} (h : Works k (14,21)) : ∃ q ∈ extra, Works k q := by
  obtain ⟨good,support,_⟩ := ready h
  have avoid := quiet support (clearCore (14,21) (by decide +kernel))
  by_cases d : 'D' ∈ few k
  · by_cases e : 'H' ∈ few k
    · by_cases c : 'C' ∈ few k
      · have scope : few k ⊆ three := by
          intro a ha
          apply Classical.byContradiction
          intro no
          have nd : (a :: three).Nodup := List.nodup_cons.mpr ⟨no,by decide +kernel⟩
          have larger : a :: three ⊆ few k := by simp [three,d,e,c,ha]
          have count := nd.length_le_of_subset larger
          simp [three,few] at count
        by_cases hook : k '[' = 'D'
        · exact ⟨(15,2),by decide +kernel,usable good avoid scope special.2 (by rw [hook];decide +kernel)⟩
        exact ⟨(1,13),by decide +kernel,usable good avoid scope special.1 (by simpa using hook)⟩
      exact ⟨(18,12),by decide +kernel,
        coreOption (f := ['C']) good avoid (by decide +kernel) (by simpa using c)⟩
    exact ⟨(17,11),by decide +kernel,
      coreOption (f := ['H']) good avoid (by decide +kernel) (by simpa using e)⟩
  exact ⟨(12,19),by decide +kernel,
    coreOption (f := ['D']) good avoid (by decide +kernel) (by simpa using d)⟩

end Zodiac.Choices
