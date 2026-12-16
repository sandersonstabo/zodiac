import Zodiac.Covering.Quiet

namespace Zodiac.Covering

open Rotation Catalog Clues Partial Multiplicity

def shared (m : Mask) := m.filter fun e => inner.contains e.1

def room (m : Mask) (a : Char) :=
  inner.filter fun i => m.all fun e => e.1 != i || e.2 == a

def transfer (m n : Mask) : Bool :=
  (shared n).all (shared m).contains &&
  units.all fun a =>
    let required := bits (fiber m a)
    let free := bits (room m a)
    let target := bits (fiber n a)
    routes.all fun c => !(contained required c) || accepts ((free &&& c) ||| target)

variable {m n : Mask} {k : Key Char}

theorem available (h : Agrees k m) (a : Char) : group k a ⊆ room m a := by
  intro i hi
  obtain ⟨mem,eq⟩ := group_iff.mp hi
  refine List.mem_filter.mpr ⟨mem,List.all_eq_true.mpr ?_⟩
  rintro ⟨s,b⟩ hb
  by_cases same : s = i
  · subst s
    have agree : k i = b := h (i,b) hb mem
    simp [agree.symm.trans eq]
  simp [same]

theorem preservation (h : Supports k m) (test : transfer m n) : Supports k n := by
  rw [transfer,Bool.and_eq_true] at test
  constructor
  · intro x hx inside
    have v : x ∈ shared n := List.mem_filter.mpr ⟨hx,by simpa using inside⟩
    have found := List.all_eq_true.mp test.1 x v
    exact h.1 x (List.mem_filter.mp (List.contains_iff_mem.mp found)).1 inside
  intro a ha
  obtain ⟨c,hc,sub⟩ := h.2 a ha
  have testAt := List.all_eq_true.mp (List.all_eq_true.mp test.2 a ha) (bits c)
    (List.mem_map_of_mem (f := bits) hc)
  have inside : fiber m a ⊆ c := fun _ mem => sub (List.mem_append_right _ mem)
  have ok : accepts (bits (retain (room m a) c ++ fiber n a)) = true := by
    rw [appendBits,filterBits]
    simpa only [subsetBits.mpr inside,Bool.not_true,Bool.false_or] using testAt
  obtain ⟨d,hd,fit⟩ := accepts_iff.mp ok
  refine ⟨d,hd,?_⟩
  intro i hi
  apply fit
  rcases List.mem_append.mp hi with left|right
  · exact List.mem_append_left _ (keep.mpr ⟨sub (List.mem_append_left _ left),available h.1 a left⟩)
  exact List.mem_append_right _ right

def select (p : Spot) : Spot :=
  if p.2 = 7 then (15,7) else if p.1 = 10 then (10,17) else (15,p.2)

def confirmed (p : Spot) :=
  !possible p || blank p || basis.contains p ||
    (basis.contains (select p) && transfer (pins p) (pins (select p)))

set_option maxRecDepth 8192
set_option maxHeartbeats 60000000

theorem readyBasis : ∀ p ∈ basis, Given (pins p) := by decide +kernel

theorem verified : spots.all confirmed = true := by decide +kernel

theorem complete : Complete := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  rintro k ⟨p,hp,h⟩
  obtain ⟨initial,support,feasible⟩ := ready h
  have options := List.all_eq_true.mp verified p hp
  simp only [confirmed,feasible,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,List.contains_iff_mem] at options
  rcases options with (empty|inBasis)|⟨picked,yes⟩
  · obtain ⟨q,_,hq,v⟩ := placeQuiet initial (quiet support empty)
    exact ⟨q,hq,v⟩
  · exact ⟨p,inBasis,h⟩
  exact ⟨_,picked,extend (readyBasis _ picked) initial (preservation support yes)⟩

end Zodiac.Covering
