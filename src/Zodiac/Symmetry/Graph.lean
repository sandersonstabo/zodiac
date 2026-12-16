import Zodiac.Symmetry.Edges

namespace Zodiac.Symmetry

open Rotation Counting Orders

variable {s t : Word} {v : View} {f g : Key Char}

theorem back (h : equivalent v s t) : equivalent v t s := fun w => (h w).symm

theorem rename (hs : same s z13) (h : equivalent v s t) : ∃ f : Key Char, t.map f = s := by
  obtain ⟨k,_,eq⟩ := (h (s.map paint)).mp ⟨_,works tests.1 _,rfl⟩
  refine ⟨unpaint ∘ k,?_⟩
  rw [← List.map_map,eq,List.map_map]
  simpa only [List.map_id] using List.map_congr_left (f := unpaint ∘ paint) (g := id)
    (fun c hc => decode c (inOld.mpr (hs.1 hc)))

structure Link (s t : Word) (f g : Key Char) : Prop where
  start : same s z13
  finish : same t z13
  forward : s.map f = t
  backward : t.map g = s

theorem Link.swap (m : Link s t f g) : Link t s g f :=
  ⟨m.finish,m.start,m.backward,m.forward⟩

theorem Link.inverse (m : Link s t f g) {a : Char} (ha : a ∈ old) : g (f a) = a := by
  have eq : s.map (g ∘ f) = s.map id := by rw [← List.map_map,m.forward,m.backward,List.map_id]
  exact List.map_inj_left.mp eq _ (m.start.2 (inOld.mp ha))

theorem Link.toOld (m : Link s t f g) {a : Char} (ha : a ∈ old) : f a ∈ old := by
  apply inOld.mpr
  apply m.finish.1
  rw [← m.forward]
  exact List.mem_map_of_mem (m.start.2 (inOld.mp ha))

theorem Link.one (m : Link s t f g) (a : Char) (ha : a ∈ old) (b : Char) (hb : b ∈ old)
    (eq : f a = f b) : a = b :=
  (m.inverse ha).symm.trans ((congrArg g eq).trans (m.inverse hb))

theorem Link.perm (m : Link s t f g) : (old.map f).Perm old := by
  have nd : old.Nodup := by decide +kernel
  apply (List.perm_ext_iff_of_nodup (ndMap nd m.one) nd).mpr
  intro a
  rw [List.mem_map]
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact m.toOld hb
  exact fun ha => ⟨_,m.swap.toOld ha,m.swap.inverse ha⟩

theorem Link.pass (m : Link s t f g) (h : equivalent v s t) {k : Key Char} (ok : admits v k) :
    ∃ j, admits v j ∧ ∀ a ∈ old, j (f a) = k a := by
  obtain ⟨j,hj,eq⟩ := (h _).mp ⟨k,ok,rfl⟩
  rw [← m.forward,List.map_map,List.map_inj_left] at eq
  exact ⟨j,hj,fun _ ha => eq _ (m.start.2 (inOld.mp ha))⟩

theorem Link.possible (m : Link s t f g) (h : equivalent v s t) {a b : Char} (ha : a ∈ old)
    (hb : b ∈ old) (ok : edge a b = false) : edge (f a) (f b) = false := by
  obtain ⟨k,hk,eq⟩ := (edges v _ ha _ hb).mpr ok
  obtain ⟨j,hj,same⟩ := m.pass h hk
  exact (edges v _ (m.toOld ha) _ (m.toOld hb)).mp
    ⟨j,hj,(same _ ha).trans (eq.trans (same _ hb).symm)⟩

theorem Link.preserve (m : Link s t f g) (h : equivalent v s t) {a b : Char} (ha : a ∈ old)
    (hb : b ∈ old) : edge (f a) (f b) = edge a b := by
  have forward := m.possible h ha hb
  have backward := m.swap.possible (back h) (m.toOld ha) (m.toOld hb)
  rw [m.inverse ha,m.inverse hb] at backward
  cases h1 : edge a b <;> cases h2 : edge (f a) (f b) <;> simp_all

theorem Link.neighbors (m : Link s t f g) (h : equivalent v s t) {a : Char} (ha : a ∈ old) :
    ((adjacency a).map f).Perm (adjacency (f a)) := by
  have e := m.perm.filter (edge (f a))
  rw [List.filter_map] at e
  have eq : old.filter (edge (f a) ∘ f) = adjacency a :=
    List.filter_congr fun _ hb => m.preserve h ha hb
  rw [eq] at e
  exact e

theorem Link.degrees (m : Link s t f g) (h : equivalent v s t) {a : Char} (ha : a ∈ old) :
    degree (f a) = degree a := by
  have eq := (m.neighbors h ha).length_eq
  simpa [degree] using eq.symm

theorem Link.profiles (m : Link s t f g) (h : equivalent v s t) {a : Char} (ha : a ∈ old) :
    profile (f a) = profile a := by
  unfold profile
  rw [m.degrees h ha]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨b,hb,eq⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ((m.neighbors h ha).mem_iff.mpr hb)
    exact ⟨_,hc,(m.degrees h (List.mem_filter.mp hc).1).symm.trans eq⟩
  rintro ⟨b,hb,eq⟩
  refine ⟨f b,(m.neighbors h ha).mem_iff.mp (List.mem_map_of_mem hb),?_⟩
  exact (m.degrees h (List.mem_filter.mp hb).1).trans eq

end Zodiac.Symmetry
