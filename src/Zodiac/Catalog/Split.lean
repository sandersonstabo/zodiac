import Zodiac.Catalog.Extremes

namespace Zodiac.Catalog

open Rotation

variable {t s : Word} {i j : Char}

def Linked (i j : Char) := i ≠ j ∧ ∃ e ∈ forbidden, i ∈ e ∧ j ∈ e

instance (i j : Char) : Decidable (Linked i j) := by unfold Linked; infer_instance

theorem Splits.hits (h : Splits t) (edge : Linked i j) : i ∈ t ∨ j ∈ t := by
  obtain ⟨ne,e,he,hi,hj⟩ := edge
  obtain ⟨_,sub,bad,smaller⟩ := minimal.2 e he
  by_cases a : i ∈ t
  · exact Or.inl a
  right
  apply Classical.byContradiction
  intro b
  apply bad
  have subset : retain t e ⊆ e := List.filter_sublist.subset
  exact h e sub (smaller _ subset (fun all => a (keep.mp (all hi)).2)) (by
    intro l hl
    refine smaller _ (fun x hx => ?_) ?_
    · rcases List.mem_cons.mp hx with rfl | seen
      · exact hl
      exact subset seen
    intro all
    have u := (List.mem_cons.mp (all hi)).resolve_right (fun hi => a (keep.mp hi).2)
    have v := (List.mem_cons.mp (all hj)).resolve_right (fun hj => b (keep.mp hj).2)
    exact ne (u.trans v.symm))

theorem splits_iff : Splits t ↔ ∀ i j, Linked i j → i ∈ t ∨ j ∈ t := by
  constructor
  · exact fun h _ _ linked => h.hits linked
  intro hit s subset original extend
  apply (classification.2.2.2 s subset).1.mpr
  intro e he small
  apply original.clear e he
  intro i hi
  apply keep.mpr
  refine ⟨small hi,?_⟩
  apply Classical.byContradiction
  intro out
  apply (extend i (small hi)).clear e he
  intro j hj
  apply List.mem_cons.mpr
  by_cases same : j = i
  · exact .inl same
  exact .inr (keep.mpr ⟨small hj,(hit j i ⟨same,_,he,hj,hi⟩).resolve_right out⟩)

set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

def adjacent (e : Word) := ∀ i ∈ e, ∀ j ∈ e, i = j ∨ i ∈ frame ∨ j ∈ frame

instance (e : Word) : Decidable (adjacent e) := by unfold adjacent; infer_instance

theorem frameTest : ∀ e ∈ forbidden, adjacent e := by decide +kernel

theorem factor : Splits frame := by
  apply splits_iff.mpr
  rintro i j ⟨ne,e,he,hi,hj⟩
  exact (frameTest e he i hi j hj).resolve_left ne

abbrev Pair := Char × Char

def matching : List Pair :=
  [('A','f'),('E','#'),('N','8'),('z','|'),('0','?'),('K','J'),('M','R'),('[','9'),('C','P'),('O','T')]

def extended : List Pair := ('L','L') :: ('W','W') :: matching

def separate (p q : Pair) := p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

instance (p q : Pair) : Decidable (separate p q) := by unfold separate; infer_instance

theorem disjoint : extended.Pairwise separate := by decide +kernel

theorem partners : ∀ p ∈ matching, Linked p.1 p.2 := by decide +kernel

theorem reserves : ∀ i ∈ frame, Linked i 'L' ∧ Linked i 'W' := by decide +kernel

def select (t : Word) (p : Pair) := if p.1 ∈ t then p.1 else p.2

theorem uniqueSelection (t : Word) : (extended.map (select t)).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ disjoint
  intro p q diff
  unfold select
  split <;> split <;> simp_all [separate]

theorem gap (h : Splits t) (hi : i ∈ frame) (absent : i ∉ t) : 12 ≤ t.length := by
  obtain ⟨l,w⟩ := reserves i hi
  have subset : extended.map (select t) ⊆ t := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    have available : p.1 ∈ t ∨ p.2 ∈ t := by
      rcases List.mem_cons.mp hp with eq | tail
      · exact eq.symm ▸ Or.inl ((h.hits l).resolve_left absent)
      rcases List.mem_cons.mp tail with eq | m
      · exact eq.symm ▸ Or.inl ((h.hits w).resolve_left absent)
      exact h.hits (partners _ m)
    unfold select
    split
    · assumption
    exact available.resolve_left (by assumption)
  have size := (uniqueSelection t).length_le_of_subset subset
  rw [List.length_map] at size
  exact size

theorem least : Least := by
  refine ⟨by decide +kernel,by decide +kernel,factor,?_⟩
  intro t h
  by_cases large : 12 ≤ t.length
  · exact Or.inr large
  left
  intro i hi
  exact Classical.byContradiction fun missing => large (gap h hi missing)

end Zodiac.Catalog
