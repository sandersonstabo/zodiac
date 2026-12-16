import Zodiac.Ends.Color

namespace Zodiac.Ends

open Rotation Counting

def similar (f : Rule) (x s : Word) (c : Char) :=
  ∀ i ∈ List.range x.length, ∀ a ∈ x, f i (shade s c a) = f i a

def options (f : Rule) (x w : Word) := w.Perm x ∧ compliant f 0 w

theorem sameColor {f : Rule} {x s w : Word} {c : Char} (p : w.Perm x) (h : similar f x s c) :
    compliant f 0 (paint s c w) ↔ compliant f 0 w := by
  simp only [compliant,paint,List.length_map,Nat.zero_add]
  have same (j : Nat) (hj : j ∈ List.range w.length) :
      f j ((w.map (shade s c)).getD j ' ') = f j (w.getD j ' ') := by
    have hi := List.mem_range.mp hj
    have le : j < (w.map (shade s c)).length := by simpa
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem le,List.getElem_map]
    exact h j (by rw [←p.length_eq]; exact hj) w[j] (p.mem_iff.mp (List.getElem_mem hi))
  exact ⟨fun a j hj => (same j hj).symm.trans (a j hj),fun a j hj => (same j hj).trans (a j hj)⟩

theorem appearance {s y x b : Word} {c : Char} (hc : c ∈ s)
    (hp : b.Perm (paint s c x)) (part : y.Perm (color s x)) :
    color s (repaint s b y) = y ∧ (repaint s b y).Perm x ∧ paint s c (repaint s b y) = b := by
  have info := withoutColor s c hc x
  have rest : (remain s b).Perm (remain s x) := by
    rw [←info.1]
    exact hp.filter _
  have len := (hp.filter s.contains).length_eq
  have count : y.length = (color s b).length :=
    part.length_eq.trans (info.2.symm.trans len.symm)
  have only : ∀ a ∈ b, a ∈ s → a = c := by
    intro a ha hit
    obtain ⟨d,_,eq⟩ := List.mem_map.mp (hp.mem_iff.mp ha)
    by_cases h : d ∈ s
    · simpa [shade,h,eq_comm] using eq
    · have e : d = a := by simpa [shade,h] using eq
      exact False.elim (h (e.symm ▸ hit))
  have sub : y ⊆ s := fun _ hy =>
    List.contains_iff_mem.mp (List.mem_filter.mp (part.mem_iff.mp hy)).2
  obtain ⟨p,q,r⟩ := restoreInfo s c b y only sub count
  refine ⟨p,?_,r⟩
  have a : (color s (repaint s b y)).Perm (color s x) := by rw [p]; exact part
  have d : (remain s (repaint s b y)).Perm (remain s x) := by rw [q]; exact rest
  exact (List.filter_append_perm s.contains _).symm.trans
    ((a.append d).trans (List.filter_append_perm s.contains _))

theorem groupColors {s x : Word} {c : Char} {f : Rule} {m n : Nat}
    (hc : c ∈ s) (h : similar f x s c) (model : Size (options f (paint s c x)) m)
    (parts : Size (fun w => List.Perm w (color s x)) n) :
    Size (options f x) (m*n) := by
  let B := fun (b w : Word) => w.Perm x ∧ paint s c w = b
  have each (b : Word) (hb : options f (paint s c x) b) : Size (B b) n := by
    have identity (y : Word) (p : y.Perm (color s x)) := (appearance hc hb.1 p).1
    have image := parts.image (repaint s b) (by
      intro u hu v hv e
      rw [←identity u hu,e,identity v hv])
    apply image.transport
    intro w
    constructor
    · rintro ⟨y,p,rfl⟩
      exact (appearance hc hb.1 p).2
    · rintro ⟨p,eq⟩
      exact ⟨color s w,p.filter _,by rw [←eq,restoring _ _ hc]⟩
  have tally := Profiles.fiber model B each
    (by intro _ _ _ _ _ a b; exact a.2.symm.trans b.2)
  apply tally.transport
  intro w
  constructor
  · rintro ⟨_,⟨_,ok⟩,p,rfl⟩
    exact ⟨p,(sameColor p h).mp ok⟩
  · rintro ⟨p,ok⟩
    exact ⟨paint s c w,⟨p.map _,(sameColor p h).mpr ok⟩,p,rfl⟩

theorem uncolored (x : Word) :
    Size (fun w => List.Perm w x) (waysFor (fun _ _ => true) 0 x x.length) := by
  apply (countWays _ 0 x _ rfl).transport
  intro w
  exact ⟨And.left,fun p => ⟨p,fun _ _ => rfl⟩⟩

end Zodiac.Ends
