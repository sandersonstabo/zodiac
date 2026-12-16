import Zodiac.Sites.Route

namespace Zodiac.Sites

open Rotation Clues Covering Partial

def erased (p : Spot) := demands .replace 11 p

def OpenExcept (k : Key Char) :=
  ∀ s ∈ "AN0M".toList, k s ∈ units → k s = 'E'

def interior (q : Spot × Word) :=
  q.1 ∈ places .replace 11 ∧ Given (erased q.1) ∧
  (∀ x ∈ erased q.1, x.1 ∉ inner) ∧ fiber (erased q.1) 'E' = [] ∧
  ∀ a ∈ units, accepts (bits (limit q.2 a ++ fiber (erased q.1) a)) = true

instance (q : Spot × Word) : Decidable (interior q) := by unfold interior; infer_instance

set_option maxRecDepth 8192 in
theorem interiors : ∀ q ∈ options, interior q := by decide +kernel

theorem alternative {k : Key Char} (good : Sound k) (avoid : OpenExcept k) : Admits k .replace 11 := by
  obtain ⟨⟨p,f⟩,hp,free⟩ := escape k
  obtain ⟨mem,given,apart,empty,inside⟩ := interiors _ hp
  refine ⟨p,mem,realize given good ⟨fun t ht h => False.elim (apart t ht h),?_⟩⟩
  intro a ha
  by_cases eq : a = 'E'
  · subst a
    change fiber (demands .replace 11 p) 'E' = [] at empty
    rw [empty,List.append_nil]
    exact good.2 _
  obtain ⟨c,hc,sub⟩ := accepts_iff.mp (inside a ha)
  refine ⟨c,hc,?_⟩
  intro i hi
  apply sub
  rcases List.mem_append.mp hi with old|fixed
  · apply List.mem_append_left
    obtain ⟨mem,letter⟩ := group_iff.mp old
    have out : i ∉ "AN0M".toList := fun e => eq (letter.symm.trans (avoid _ e (letter.symm ▸ ha)))
    have split : ∀ x ∈ inner, x ∉ "AN0M".toList → x ∈ ['E','z','K','['] := by decide +kernel
    have v := split _ mem out
    unfold limit
    split
    next chosen =>
      have none := free a chosen
      simp [few] at none
      simp at v ⊢
      grind
    exact v
  exact List.mem_append_right _ fixed

def aside (m : Mask) (v : Char) :=
  units.all fun a => a == v || a == 'E' || (fiber m a).any fun i => !(inner.contains i)

theorem secondary {m : Mask} {k : Key Char} {v : Char} (h : Supports k m) (outside : aside m v)
    (hv : v ∉ "AN0M".toList.map k) : OpenExcept k := by
  intro i hi bad
  have ne : k i ≠ v := fun e => hv (List.mem_map.mpr ⟨i,hi,e⟩)
  have found := List.all_eq_true.mp outside _ bad
  simp only [Bool.or_eq_true,beq_iff_eq,ne,false_or,List.any_eq_true] at found
  rcases found with e|⟨x,hx,absent⟩
  · exact e
  obtain ⟨c,hc,sub⟩ := h.2 _ bad
  have mem : i ∈ inner := (show "AN0M".toList ⊆ inner by decide +kernel) hi
  have use := sealed c hc i hi (sub (List.mem_append_left _ (group_iff.mpr ⟨mem,rfl⟩)))
  have seen := use (sub (List.mem_append_right _ hx))
  simp [seen] at absent

end Zodiac.Sites
