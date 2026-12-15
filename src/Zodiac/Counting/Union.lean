import Zodiac.Counting.Intersections

namespace Zodiac.Counting

open Rotation Misprint Completion

abbrev Label := Placement × Word

def Tagged (stock : Bool) (t : Trial) (z : Label) := t.1 = z.1 ∧ Match stock t.1 t.2 z.2

def All (stock : Bool) (z : Label) := possible z.1 ∧ Match stock z.1 [] z.2

def ExtraCopy (stock : Bool) (z : Label) := ∃ v ∈ pairs, Tagged stock (pair v) z

def Chosen (stock : Bool) (z : Label) := All stock z ∧ ¬ExtraCopy stock z

def AnyReading (stock : Bool) (w : Word) := ∃ p, possible p ∧ Match stock p [] w

variable {stock : Bool} {z : Label} {p q : Placement} {w : Word}

theorem tagSize {t : Trial} (h : t ∈ trials) (stock : Bool) :
    Size (Tagged stock t) (number stock t.1 t.2) := by
  have n := (matchSize h stock).image (fun w => (t.1,w)) (by simp)
  apply n.transport
  intro z
  constructor
  · rintro ⟨w,a,rfl⟩
    exact ⟨rfl,a⟩
  · rintro ⟨eq,a⟩
    exact ⟨z.2,a,Prod.ext eq rfl⟩

theorem countAll (stock : Bool) : Size (All stock) (subtotal stock ordinary) := by
  have n := Size.sum (by decide +kernel : survivors.Nodup)
    (fun p => Tagged stock (p,[])) (fun p => number stock p [])
    (fun p hp => tagSize (ordinaryTrial (possibleOf hp)) stock)
    (fun _ _ _ _ _ h k => h.1.trans k.1.symm)
  simp only [subtotal,ordinary,List.map_map,Function.comp_def]
  apply n.transport
  intro z
  constructor
  · rintro ⟨p,hp,e,m⟩
    exact ⟨e ▸ possibleOf hp,e ▸ m⟩
  · rintro ⟨h,zs⟩
    exact ⟨z.1,survivor h,rfl,zs⟩

theorem both {v : Nat × Nat} (hv : v ∈ pairs) (h : Tagged stock (pair v) z) :
    Match stock (v.1,2) [] z.2 ∧ Match stock (v.2,2) [] z.2 :=
  (overlapIff (p := (v.1,2)) (pairBounds _ hv).2.2.2.1 rfl).mp h.2

theorem countExtra (stock : Bool) :
    Size (ExtraCopy stock) (subtotal stock (pairs.map pair)) := by
  unfold ExtraCopy subtotal
  rw [List.map_map]
  apply Size.sum (by decide : pairs.Nodup) (fun v => Tagged stock (pair v))
  · exact fun v hv => tagSize (pairBounds v hv).2.2.2.2 stock
  · intro v hv u hu z fv fu
    have first := fv.1.trans fu.1.symm
    obtain ⟨_,lv,_,pv,_⟩ := pairBounds v hv
    obtain ⟨_,lu,_,pu,_⟩ := pairBounds u hu
    have last := laterEqual pv pu lv lu (both hv fv).2 (both hu fu).2
    have e1 := congrArg Prod.fst first
    have e2 := congrArg Prod.fst last
    exact Prod.ext e1 e2

theorem extraSubset (h : ExtraCopy stock z) : All stock z := by
  obtain ⟨v,hv,tag⟩ := h
  have eq : (v.1,2) = z.1 := tag.1
  exact ⟨eq ▸ (pairBounds v hv).2.2.1,eq ▸ (both hv tag).1⟩

theorem dropSmaller (h : All stock (p,w)) (k : All stock (q,w)) (lt : p.1 < q.1) :
    ExtraCopy stock (p,w) := by
  obtain ⟨a,b,r⟩ := mustPair h.1 k.1 lt h.2 k.2
  have ep : (p.1,2) = p := Prod.ext rfl a.symm
  have eq : (q.1,2) = q := Prod.ext rfl b.symm
  refine ⟨_,r,ep,?_⟩
  change Match stock (p.1,2) (words (q.1,2)) w
  rw [ep,eq]
  exact (overlapIff k.1 (a.trans b.symm)).mpr ⟨h.2,k.2⟩

theorem projectOne (a : Label) (ha : Chosen stock a) (b : Label) (hb : Chosen stock b)
    (same : a.2 = b.2) : a = b := by
  obtain ⟨p,u⟩ := a
  obtain ⟨q,v⟩ := b
  change u = v at same
  subst v
  have h := ha.1
  have k := hb.1
  have notA : ¬p.1 < q.1 := fun lt => ha.2 (dropSmaller h k lt)
  have notB : ¬q.1 < p.1 := fun lt => hb.2 (dropSmaller k h lt)
  have equal := alignedInches h.1 h.2 k.2
  exact Prod.ext (Prod.ext (show p.1 = q.1 by omega) equal) rfl

theorem projectOnto (w : Word) : (∃ z, Chosen stock z ∧ z.2 = w) ↔ AnyReading stock w := by
  constructor
  · rintro ⟨z,⟨h,_⟩,rfl⟩
    exact ⟨z.1,h⟩
  · rintro ⟨p,hp,m⟩
    by_cases dup : ExtraCopy stock (p,w)
    · obtain ⟨v,hv,a⟩ := dup
      obtain ⟨_,bound,_,hq,_⟩ := pairBounds v hv
      refine ⟨((v.2,2),w),⟨⟨hq,(both hv a).2⟩,?_⟩,rfl⟩
      rintro ⟨u,hu,t⟩
      have eq : u.1 = v.2 := congrArg Prod.fst t.1
      have small := (pairBounds _ hu).1
      omega
    · exact ⟨(p,w),⟨⟨hp,m⟩,dup⟩,rfl⟩

theorem unionCount (stock : Bool) :
    Size (AnyReading stock) (subtotal stock ordinary - subtotal stock (pairs.map pair)) := by
  have n := (countAll stock).diff (countExtra stock) (fun _ => extraSubset)
  exact (n.image Prod.snd projectOne).transport projectOnto

end Zodiac.Counting
