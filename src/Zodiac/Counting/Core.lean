import Zodiac.Counting.Board

namespace Zodiac.Counting.Board

open Rotation Misprint

variable {b : Board} {x y : Char} {alphabet : Word} {g k : Key Char}

theorem memFree : x ∈ b.free ↔ x ∈ b.text ∧ x ∉ b.repeaters ∧ x ∉ b.fixed := by
  simp [free]

theorem memNeighbors : x ∈ b.neighbors y ↔ x ∈ b.repeaters ∧ (x,y) ∈ b.edges := by
  simp [neighbors]

theorem memRange : y ∈ b.range alphabet g x ↔
    y ∈ alphabet ∧ y ≠ 'E' ∧ ∀ a ∈ b.neighbors x, g a ≠ y := by
  simp [range,omitted]

theorem Solves.core (h : b.Valid alphabet) (s : b.Solves alphabet g) : b.Core alphabet g := by
  refine ⟨?_,fun a ha x hx => s.arcs a ha x (h.covers x hx).1,s.spare⟩
  intro a ha
  obtain ⟨pos,no⟩ := h.covers a ha
  obtain ⟨letter,zero⟩ := s.values a pos
  refine List.mem_filter.mpr ⟨letter,decide_eq_true ⟨fun eq => no (zero.mp eq),s.rule a ha,?_⟩⟩
  intro m hm
  rw [← s.pins _ hm]
  exact ⟨fun eq => congrArg g eq.symm,s.arcs _ ha _ (h.pin m hm).1⟩

theorem Core.letters (c : b.Core alphabet g) (hx : x ∈ b.repeaters) :
    g x ∈ alphabet ∧ b.fits x (g x) := by
  obtain ⟨a,e⟩ := List.mem_filter.mp (c.palette x hx)
  exact ⟨a,of_decide_eq_true e⟩

theorem Core.agree (c : b.Core alphabet g) (hk : b.repeaters.map k = b.repeaters.map g) :
    b.Core alphabet k := by
  have e := List.map_inj_left.mp hk
  refine ⟨fun x hx => by rw [e x hx];exact c.palette x hx,?_,?_⟩
  · intro a ha x hx
    rw [e a ha,e x hx]
    exact c.edges _ ha _ hx
  · exact c.spare.imp (fun f x hx => (e x hx).symm ▸ f x hx)
      (fun m x hx => (e x hx).symm ▸ m x hx)

theorem removeSize {u v : Word} (nd : u.Nodup) (nv : v.Nodup) (sub : v ⊆ u) :
    (u.filter fun c => !v.contains c).length = u.length - v.length := by
  have a : Size (fun x => x ∈ u) u.length := ⟨u,nd,rfl,fun _ => Iff.rfl⟩
  have d : Size (fun x => x ∈ v) v.length := ⟨v,nv,rfl,fun _ => Iff.rfl⟩
  exact Size.unique ⟨_,List.filter_sublist.nodup nd,rfl,fun x => by simp⟩ (a.diff d (fun _ ha => sub ha))

theorem Core.degree (h : b.Valid alphabet) (c : b.Core alphabet g) (hx : x ∈ b.free) :
    (b.range alphabet g x).length = alphabet.length - ((b.neighbors x).length + 1) := by
  have nn : (b.neighbors x).Nodup := List.filter_sublist.nodup h.distinctR
  have single (a : Char) (ha : a ∈ b.neighbors x) := c.letters (memNeighbors.mp ha).1
  have nd : (b.omitted g x).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro mem
      obtain ⟨a,ha,e⟩ := List.mem_map.mp mem
      exact (single a ha).2.1 e
    · apply ndMap nn
      intro a ha d hd eq
      apply Classical.byContradiction
      intro ne
      have ra := (memNeighbors.mp ha).1
      have rd := (memNeighbors.mp hd).1
      rcases h.apart x hx a ha d hd ne with e|e
      · exact c.edges a ra d rd e eq
      · exact c.edges d rd a ra e eq.symm
  have sub : b.omitted g x ⊆ alphabet := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|mem
    · exact h.includes
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
    exact (single d hd).1
  simpa [omitted,range] using removeSize h.distinct nd sub

theorem Core.gridSize (h : b.Valid alphabet) (c : b.Core alphabet g) :
    Size (Draw b.free (Grid b.free (b.range alphabet g))) (b.rest alphabet) := by
  have size := grid (A := b.range alphabet g) h.distinctF
    (fun x _ => List.filter_sublist.nodup h.distinct)
  unfold rest
  rw [List.map_congr_left (fun x hx => (c.degree h (x := x) hx).symm)]
  exact size

end Zodiac.Counting.Board
