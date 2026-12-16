import Zodiac.Swap.Label

namespace Zodiac.Swap

open Rotation Orders Counting Panel Partial Multiplicity

def free : Menu := ⟨alphabet,alphabet,alphabet,alphabet,alphabet,alphabet,alphabet⟩

theorem constraints (k : Key Char) : Shared k ↔ Upper k Covering.inner ∧ Distinct k := by
  rw [← localRules]
  constructor
  · rintro ⟨upper,j,eq,good⟩
    exact ⟨fun _ ha => upper _ (Covering.domain.1 ha),fun a =>
      Covering.hasCycle good (Covering.shortSub (List.map_congr_left eq) a)⟩
  intro sound
  have support : Covering.Supports k [] := by
    refine ⟨by simp [Covering.Agrees],fun a _ => ?_⟩
    simpa [fiber,signs] using sound.2 a
  obtain ⟨j,eq,_,good,_⟩ := Covering.realize (by decide +kernel) sound support
  exact ⟨fun _ ha => sound.1 _ (Covering.domain.2.1 ha),j,List.map_inj_left.mp eq,good⟩

theorem atB (k : Key Char) (h : k '0' = 'B') : Shared k ↔ InRow free k := by
  rw [constraints,InRow,fit_iff]
  have all : Covering.inner = ['A','E','N','z','0','K','M','['] := rfl
  have out : 'B' ∈ outer := by decide +kernel
  have upper : 'B' ∈ alphabet := by decide +kernel
  simp only [free,all,Upper,List.forall_mem_cons,h]
  grind

theorem labels (x : Char) (hx : x ∈ alphabet) (k : Key Char) (hk : Shared k) :
    Shared (Panel.flip x ∘ k) := by
  rw [constraints] at hk ⊢
  have iff (a b : Char) : Panel.flip x a = Panel.flip x b ↔ a = b :=
    ⟨fun eq => by rw [← twice x a,eq,twice],fun eq => by rw [eq]⟩
  constructor
  · intro i hi
    have old := hk.1 _ hi
    have letter : 'B' ∈ alphabet := by decide +kernel
    simp only [Function.comp_apply,Panel.flip]
    split <;> first | assumption | split <;> assumption
  simpa only [Distinct,Function.comp_apply,ne_eq,iff] using hk.2

theorem count : Count := by
  intro s hs
  have seen (k : Key Char) (h : Shared k) : k '0' ∈ alphabet := h.1 _ (by decide +kernel)
  have card := general (by decide +kernel : Clean free) atB (by decide +kernel) seen labels
  have qty : alphabet.length * magnitude (fresh free) = 198057600 := by decide +kernel
  rw [qty] at card
  exact ((fixed _ _ hs _ _).mpr card).transport (fun w => (criterion _ hs w).symm)

end Zodiac.Swap
