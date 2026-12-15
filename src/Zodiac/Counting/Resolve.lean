import Zodiac.Counting.Core

namespace Zodiac.Counting.Board

open Rotation Misprint

variable {b : Board} {x : Char} {alphabet : Word} {g k u : Key Char}

def join (b : Board) (g u : Key Char) (x : Char) : Char :=
  if x ∈ b.repeaters then g x
  else ((b.pinned.find? (fun m => m.1 == x)).map Prod.snd).getD (u x)

theorem joined (b : Board) (g u : Key Char) :
    b.repeaters.map (b.join g u) = b.repeaters.map g :=
  List.map_congr_left (fun x hx => by simp [join,hx])

theorem joinedFree (hx : x ∈ b.free) : b.join g u x = u x := by
  obtain ⟨_,hr,hf⟩ := memFree.mp hx
  have empty : b.pinned.find? (fun m => m.1 == x) = none := by
    apply List.find?_eq_none.mpr
    intro m hm eq
    exact hf (List.mem_map.mpr ⟨m,hm,eq_of_beq eq⟩)
  simp [join,hr,empty]

theorem Core.joinedPin (h : b.Valid alphabet) (c : b.Core alphabet g)
    (u : Key Char) (m : Mark) (hm : m ∈ b.pinned) : b.join g u m.1 = m.2 := by
  unfold join
  split
  next hr => exact ((c.letters hr).2.2.2 m hm).1 rfl
  next =>
    cases e : b.pinned.find? (fun q => q.1 == m.1) with
    | none => exact False.elim (List.find?_eq_none.mp e m hm (by simp))
    | some q =>
      have found := List.find?_some e
      exact h.unique q (List.mem_of_find?_eq_some e) m hm (eq_of_beq found)

theorem casesText (hx : x ∈ b.text) :
    x ∈ b.repeaters ∨ (∃ m ∈ b.pinned, m.1 = x) ∨ x ∈ b.free := by
  by_cases hr : x ∈ b.repeaters
  · exact .inl hr
  by_cases hf : x ∈ b.fixed
  · exact .inr (.inl (List.mem_map.mp hf))
  exact .inr (.inr (memFree.mpr ⟨hx,hr,hf⟩))

theorem Core.resolve (h : b.Valid alphabet) (c : b.Core alphabet g)
    (rep : b.repeaters.map k = b.repeaters.map g) (pin : ∀ m ∈ b.pinned, k m.1 = m.2)
    (room : Grid b.free (b.range alphabet g) k) : b.Solves alphabet k := by
  have ck := c.agree rep
  refine ⟨?_,pin,fun _ ha => (ck.letters ha).2.2.1,?_,ck.spare⟩
  · intro a ha
    rcases casesText ha with hr|⟨m,hm,rfl⟩|hf
    · obtain ⟨mem,no,_⟩ := ck.letters hr
      exact ⟨mem,iff_of_false no (h.covers _ hr).2⟩
    · rw [pin _ hm]
      exact (h.pin m hm).2
    · obtain ⟨mem,no,_⟩ := memRange.mp (room a hf)
      have nz : a ≠ '0' := fun e => (memFree.mp hf).2.2 (e.symm ▸ h.zero)
      exact ⟨mem,iff_of_false no nz⟩
  · intro a ha x hx e
    rcases casesText hx with hr|⟨m,hm,rfl⟩|hf
    · exact ck.edges a ha _ hr e
    · rw [pin _ hm]
      exact ((ck.letters ha).2.2.2 m hm).2 e
    · rw [List.map_inj_left.mp rep a ha]
      exact (memRange.mp (room x hf)).2.2 _ (memNeighbors.mpr ⟨ha,e⟩)

def WithCore (b : Board) (alphabet v : Word) (k : Key Char) :=
  b.Solves alphabet k ∧ b.repeaters.map k = v

theorem Core.box (h : b.Valid alphabet) (c : b.Core alphabet g) :
    Size (Draw b.free (b.WithCore alphabet (b.repeaters.map g))) (b.rest alphabet) := by
  apply (c.gridSize h).transport
  intro w
  constructor
  · rintro ⟨u,valid,rfl⟩
    refine ⟨b.join g u,⟨c.resolve h (joined _ _ _) (c.joinedPin h u) ?_,joined _ _ _⟩,?_⟩
    · intro a ha
      rw [joinedFree ha]
      exact valid _ ha
    · exact List.map_congr_left (fun _ hx => joinedFree hx)
  · rintro ⟨k,⟨s,rep⟩,rfl⟩
    refine ⟨k,?_,rfl⟩
    intro a ha
    obtain ⟨hx,_,un⟩ := memFree.mp ha
    obtain ⟨mem,z⟩ := s.values _ hx
    refine memRange.mpr ⟨mem,fun e => un ((z.mp e).symm ▸ h.zero),?_⟩
    intro x seen
    obtain ⟨hr,e⟩ := memNeighbors.mp seen
    rw [← List.map_inj_left.mp rep x hr]
    exact s.arcs _ hr _ hx e

theorem Core.count (h : b.Valid alphabet) (c : b.Core alphabet g) :
    Size (Draw b.text (b.WithCore alphabet (b.repeaters.map g))) (b.rest alphabet) := by
  apply exchange (c.box h)
  rintro k ⟨sk,ek⟩ l ⟨sl,el⟩
  rw [List.map_inj_left,List.map_inj_left]
  constructor
  · intro same a ha
    rcases casesText ha with hr|⟨m,hm,rfl⟩|hf
    · exact List.map_inj_left.mp (ek.trans el.symm) _ hr
    · exact (sk.pins m hm).trans (sl.pins m hm).symm
    · exact same _ hf
  · exact fun same _ hx => same _ (memFree.mp hx).1

theorem factor {n : Nat} (h : b.Valid alphabet)
    (nc : Size (Draw b.repeaters (b.Core alphabet)) n) :
    Size (Draw b.text (b.Solves alphabet)) (n * b.rest alphabet) := by
  obtain ⟨vs,nd,rfl,all⟩ := nc
  have parts (v : Word) (hv : v ∈ vs) :
      Size (Draw b.text (b.WithCore alphabet v)) (b.rest alphabet) := by
    obtain ⟨g,c,rfl⟩ := (all v).mp hv
    exact c.count h
  have joinedParts := Size.constant nd (fun v => Draw b.text (b.WithCore alphabet v)) parts (by
    rintro a _ d _ _ ⟨g,⟨_,rfl⟩,rfl⟩ ⟨k,⟨_,rfl⟩,eq⟩
    exact List.map_congr_left (fun x hx => List.map_inj_left.mp eq.symm _ (h.covers x hx).1))
  apply joinedParts.transport
  intro w
  constructor
  · rintro ⟨v,_,g,⟨s,_⟩,rfl⟩
    exact ⟨g,s,rfl⟩
  · rintro ⟨g,s,rfl⟩
    exact ⟨_,(all _).mpr ⟨g,s.core h,rfl⟩,g,⟨s,rfl⟩,rfl⟩

end Zodiac.Counting.Board
