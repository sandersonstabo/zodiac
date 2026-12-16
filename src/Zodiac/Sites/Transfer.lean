import Zodiac.Sites.Geometry

namespace Zodiac.Sites

open Rotation Catalog Clues Covering Partial

def viable (m : Mask) :=
  consistent m && units.all fun a => accepts (bits (fiber m a))

def clear (m : Mask) (v : Char) :=
  units.all fun a => a == v || (fiber m a).any fun i => !(inner.contains i)

def limitRoom (m : Mask) (v a : Char) :=
  (room m a).filter fun i => a != v || !"AN0M".toList.contains i

def carries (m n : Mask) (v : Char) :=
  (shared n).all (shared m).contains &&
  units.all fun a =>
    let required := bits (fiber m a)
    let free := bits (limitRoom m v a)
    let target := bits (fiber n a)
    routes.all fun c => !(contained required c) || accepts ((free &&& c) ||| target)

variable {m n : Mask} {k j : Key Char} {v : Char}

theorem usable (h : Supports k m) (ok : Matches j m) : viable m := by
  rw [viable,Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
  · rintro ⟨i,a⟩ hi
    exact beq_iff_eq.mpr (lookup_match ok hi)
  intro a ha
  obtain ⟨c,hc,sub⟩ := h.2 a ha
  exact accepts_iff.mpr ⟨c,hc,fun _ hi => sub (List.mem_append_right _ hi)⟩

theorem outOfRange (h : Supports k m) (openSpace : clear m v)
    (hv : v ∉ "AN0M".toList.map k) : Avoids k := by
  intro i hi bad
  have ne : k i ≠ v := fun e => hv (List.mem_map.mpr ⟨i,hi,e⟩)
  have found := List.all_eq_true.mp openSpace _ bad
  simp only [Bool.or_eq_true,beq_iff_eq,ne,false_or,List.any_eq_true] at found
  obtain ⟨x,hx,absent⟩ := found
  obtain ⟨c,hc,sub⟩ := h.2 _ bad
  have mem : i ∈ inner := (show "AN0M".toList ⊆ inner by decide +kernel) hi
  have use := sealed c hc i hi (sub (List.mem_append_left _ (group_iff.mpr ⟨mem,rfl⟩)))
  have seen := use (sub (List.mem_append_right _ hx))
  simp [seen] at absent

theorem availableAt (h : Supports k m) (hv : v ∉ "AN0M".toList.map k)
    (a : Char) : Covering.group k a ⊆ limitRoom m v a := by
  intro i hi
  refine List.mem_filter.mpr ⟨available h.1 a hi,?_⟩
  by_cases same : a = v
  · have ne : i ∉ "AN0M".toList :=
      fun mem => hv (List.mem_map.mpr ⟨i,mem,(group_iff.mp hi).2.trans same⟩)
    simp at ne
    simp [ne]
  simp [same]

theorem transfer (h : Supports k m) (hv : v ∉ "AN0M".toList.map k) (check : carries m n v) :
    Supports k n := by
  rw [carries,Bool.and_eq_true] at check
  constructor
  · intro x hx inside
    have mem : x ∈ shared n := List.mem_filter.mpr ⟨hx,by simpa using inside⟩
    have found := List.all_eq_true.mp check.1 x mem
    exact h.1 x (List.mem_filter.mp (List.contains_iff_mem.mp found)).1 inside
  intro a ha
  obtain ⟨c,hc,sub⟩ := h.2 a ha
  have part := List.all_eq_true.mp (List.all_eq_true.mp check.2 a ha) (bits c)
    (List.mem_map_of_mem (f := bits) hc)
  have inside : fiber m a ⊆ c := fun _ mem => sub (List.mem_append_right _ mem)
  have ok : accepts (bits (retain (limitRoom m v a) c ++ fiber n a)) = true := by
    rw [appendBits,filterBits]
    simpa only [subsetBits.mpr inside,Bool.not_true,Bool.false_or] using part
  obtain ⟨d,hd,fit⟩ := accepts_iff.mp ok
  refine ⟨d,hd,?_⟩
  intro i hi
  apply fit
  rcases List.mem_append.mp hi with left|right
  · exact List.mem_append_left _ (keep.mpr ⟨sub (List.mem_append_left _ left),availableAt h hv a left⟩)
  exact List.mem_append_right _ right

end Zodiac.Sites
