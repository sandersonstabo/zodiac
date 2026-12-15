import Zodiac.Capacities.Shape

namespace Zodiac.Capacities

open Rotation Counting Inventory Alphabet

variable {k j : Key Letter} {g : Word} {q : Profile} {f u : Assignment} {link : Bool}

def label (k : Key Letter) (f : Assignment) : Key Letter := fun c => f (classOf k c)

def read (k : Key Letter) (f : Assignment) := z13.map (label k f)

def extract (k : Key Letter) : Assignment :=
  fun g => if g ∈ pattern k then k (g.headD ' ') else 0

theorem restored (k : Key Letter) (c : Char) (hc : c ∈ z13) : extract k (classOf k c) = k c := by
  have member : classOf k c ∈ pattern k := group_in k c hc
  have head : (classOf k c).headD ' ' ∈ classOf k c := by
    have seen : c ∈ classOf k c := own hc
    cases h : classOf k c with
    | nil => rw [h] at seen;contradiction
    | cons => simp [List.headD]
  simp only [extract,ite_eq_left member]
  exact (mem_group.mp head).2

theorem recovers (ok : Limits q k) : Good q (pattern k) (extract k) := by
  constructor
  · intro g hg
    obtain ⟨c,hc,rfl⟩ := occurs hg
    rw [restored k c hc,mem]
    exact ok _ hc
  constructor
  · intro g hg d hd eq
    obtain ⟨c,hc,rfl⟩ := occurs hg
    obtain ⟨b,hb,rfl⟩ := occurs hd
    rw [restored k c hc,restored k b hb] at eq
    exact (equalGroup hc).mpr eq
  · intro g hg
    simp [extract,hg]

theorem preserves (h : Good q (pattern k) f) : Equivalent k (label k f) := by
  intro c hc d hd
  constructor
  · intro eq
    exact congrArg f ((equalGroup hc).mpr eq)
  · intro eq
    exact (equalGroup hc).mp (h.2.1 _ (group_in _ c hc) _ (group_in _ d hd) eq)

theorem restricted (h : Good q (pattern k) f) : Limits q (label k f) := by
  intro c hc
  rw [← sameGroup (preserves h) hc]
  exact (mem q (classOf k c) (label k f c)).mp (h.1 _ (group_in _ c hc))

theorem injective (hf : Good q (pattern k) f) (hu : Good q (pattern k) u)
    (eq : read k f = read k u) : f = u := by
  funext g
  by_cases included : g ∈ pattern k
  · obtain ⟨c,hc,rfl⟩ := occurs included
    exact List.map_inj_left.mp eq _ hc
  · rw [hf.2.2 g included,hu.2.2 g included]

def piece (link : Bool) (q : Profile) (p : Pattern) (w : Reading) :=
  ∃ k : Key Letter, mode link k ∧ Limits q k ∧ z13.map k = w ∧ pattern k = p

theorem oneShape (h : mode link k) (q : Profile) :
    Size (piece link q (pattern k)) (amount q (pattern k)) := by
  have labels := (counts q _ (uniqueGroups k)).image (read k) (fun _ hf _ hu => injective hf hu)
  apply labels.transport
  intro w
  constructor
  · rintro ⟨f,hf,rfl⟩
    have equiv := preserves hf
    exact ⟨_,copiesMode h equiv,restricted hf,rfl,(sameShape equiv).symm⟩
  · rintro ⟨j,_,hj,rfl,eq⟩
    have restoredKey := recovers hj
    rw [eq] at restoredKey
    refine ⟨_,restoredKey,List.map_inj_left.mpr ?_⟩
    intro c hc
    unfold label
    rw [← equalMembership eq hc,restored j c hc]

def patterns (link : Bool) := if link then joint else allPatterns

theorem population (link : Bool) (p : Pattern) :
    p ∈ patterns link ↔ ∃ k : Key Letter, mode link k ∧ pattern k = p := by
  cases link
  · exact exact_patterns p
  · exact joint_exact p

theorem uniquePatterns (link : Bool) : (patterns link).Nodup := by
  cases link
  · exact distinct
  · exact List.filter_sublist.nodup distinct

def total (link : Bool) (q : Profile) := ((patterns link).map (amount q)).sum

theorem countReadings (link : Bool) (q : Profile) :
    Size (Admits link q) (total link q) := by
  have each : ∀ p ∈ patterns link, Size (piece link q p) (amount q p) := by
    intro p hp
    obtain ⟨k,h,rfl⟩ := (population link p).mp hp
    exact oneShape h q
  have collected := Size.sum (uniquePatterns link) (piece link q) (amount q) each (by
    rintro _ _ _ _ _ ⟨k,_,_,rfl,rfl⟩ ⟨j,_,_,eq,rfl⟩
    exact (sameShape (equivalent_of_text eq)).symm)
  apply collected.transport
  intro w
  constructor
  · rintro ⟨_,_,k,h,fit,rfl,_⟩
    exact ⟨k,h,fit,rfl⟩
  · rintro ⟨k,h,fit,rfl⟩
    exact ⟨pattern k,(population _ _).mpr ⟨k,h,rfl⟩,k,h,fit,rfl,rfl⟩

end Zodiac.Capacities
