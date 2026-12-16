import Zodiac.Distance.Labels
import Zodiac.Distance.Probe
import Zodiac.Swap.Count

namespace Zodiac.Distance

open Rotation Orders Symmetry Counting

variable {s t pool : Word} {k j : Key Char}

theorem lift (ok : Shared k) (labels : injects (colors k) pool j) (hp : pool ⊆ Partial.alphabet) :
    Shared (j ∘ k) := by
  have good := necessary ok.2
  have reflects (a : Char) (ha : a ∈ old) (b : Char) (hb : b ∈ old) :
      (j ∘ k) a = (j ∘ k) b → k a = k b := labels.2 _ (core k ha) _ (core k hb)
  have solo : Solo (j ∘ k) :=
    rules.mpr fun a ha b hb eq => rules.mp good.1 _ ha _ hb (reflects _ ha _ hb eq)
  have n : 'N' ∈ old := by decide +kernel
  have triples : ObeysTriples (j ∘ k) := by
    intro eq
    have veto := good.2 (reflects _ n _ (by decide +kernel) eq)
    exact ⟨fun h => veto.1 (reflects _ n _ (by decide +kernel) h),
      fun h => veto.2 (reflects _ n _ (by decide +kernel) h)⟩
  exact ⟨fun _ ha => hp (labels.1 _ (core k (inOld.mpr ha))),
    (extends_over (pool := Partial.alphabet) (by decide +kernel) (by decide +kernel)).mpr ⟨solo,triples⟩⟩

theorem outside (ok : Shared k) (labels : injects (colors k) Panel.outer j) :
    Panel.Eligible (j ∘ k) := by
  have upper : Panel.outer ⊆ Partial.alphabet := by decide +kernel
  have good := lift ok labels upper
  refine (Panel.filtering _).mpr ⟨((Swap.constraints _).mp good).2,_,Panel.firstRow.1,?_⟩
  have inner : ∀ i ∈ Covering.inner, Panel.outer ⊆ Panel.first.2.get i := by decide +kernel
  intro i hi
  exact inner _ hi (labels.1 _ (core k (inOld.mpr (Covering.domain.1 hi))))

theorem restore (hs : same s z13) (ht : same t z13)
    (upper : Multiplicity.Upper k z13) (labels : injects (colors k) pool j)
    (ok : Draw t (admits .alone) ((s.map k).map j)) : Draw t (admits .alone) (s.map k) := by
  classical
  obtain ⟨p,valid,read⟩ := ok
  let related (a c : Char) := c ∈ old ∧ j (k c) = p a
  have existsOriginal (a : Char) (ha : a ∈ old) : ∃ c, related a c := by
    have appears : p a ∈ (s.map k).map j := read ▸ List.mem_map_of_mem (ht.2 (inOld.mp ha))
    obtain ⟨_,⟨c,hc,rfl⟩,e⟩ := by
      simpa only [List.mem_map] using appears
    exact ⟨c,inOld.mpr (hs.1 hc),e⟩
  let original (a : Char) := if h : a ∈ old then (existsOriginal a h).choose else a
  have agrees (a : Char) (ha : a ∈ old) : related a (original a) := by
    simpa [original,ha] using (existsOriginal a ha).choose_spec
  let q := k ∘ original
  have origin (a : Char) (ha : a ∈ old) : q a ∈ colors k := core k (agrees a ha).1
  have maps (a : Char) (ha : a ∈ old) : j (q a) = p a := (agrees a ha).2
  refine ⟨q,⟨fun i hi => upper _ (inOld.mp (agrees i (inOld.mpr hi)).1),rules.mpr ?_⟩,?_⟩
  · intro a ha b hb eq
    apply rules.mp valid.2 _ ha _ hb
    rw [← maps _ ha,← maps _ hb,eq]
  have eq : (t.map q).map j = (s.map k).map j := by
    rw [← read,List.map_map,List.map_inj_left]
    exact fun _ hi => maps _ (inOld.mpr (ht.1 hi))
  have left : t.map q ⊆ colors k := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact origin _ (inOld.mpr (ht.1 hi))
  have right := (palette hs k).1
  have cancel (u v : Word) (a : u ⊆ colors k) (b : v ⊆ colors k) (e : u.map j = v.map j) : u = v := by
    induction u generalizing v with
    | nil => simpa using e
    | cons x xs ih =>
      cases v with
      | nil => simp at e
      | cons y ys =>
        obtain ⟨h,z⟩ := List.cons.inj e
        have head := labels.2 x (a (by simp)) y (b (by simp)) h
        rw [head,ih ys (fun _ hc => a (List.mem_cons_of_mem _ hc))
          (fun _ hc => b (List.mem_cons_of_mem _ hc)) z]
  exact cancel _ _ left right eq

end Zodiac.Distance
