import Zodiac.Panel.Statements

namespace Zodiac.Panel

open Rotation Catalog Covering

def Good (g : Word) :=
  (∀ i ∈ g, '0' ∈ g → i = '0') ∧
  ('N' ∈ g → 'A' ∉ g ∧ 'E' ∉ g) ∧
  ('M' ∈ g → 'E' ∉ g ∧ 'z' ∉ g ∧ 'K' ∉ g) ∧
  ('N' ∈ g → 'M' ∈ g ∨ 'z' ∈ g → '[' ∉ g)

set_option synthInstance.maxSize 2000 in
instance (g : Word) : Decidable (Good g) := by unfold Good; infer_instance

theorem allGood : ∀ c ∈ cycles, Good c := by decide +kernel

theorem follows {g : Word} (h : Inside g) : Good g := by
  obtain ⟨c,hc,sub⟩ := h
  obtain ⟨zero,n,m,special⟩ := allGood c hc
  refine ⟨fun i hi hz => zero _ (sub hi) (sub hz),fun hn => ?_,fun hm => ?_,?_⟩
  · exact ⟨fun a => (n (sub hn)).1 (sub a),fun e => (n (sub hn)).2 (sub e)⟩
  · obtain ⟨e,z,k⟩ := m (sub hm)
    exact ⟨fun x => e (sub x),fun x => z (sub x),fun x => k (sub x)⟩
  intro hn h1 h2
  exact special (sub hn) (h1.imp (fun x => sub x) (fun x => sub x)) (sub h2)

theorem sufficient {g : Word} (sub : g ⊆ inner) (h : Good g) : Inside g := by
  obtain ⟨zero,n,m,special⟩ := h
  by_cases hz : '0' ∈ g
  · exact ⟨['0'],by decide +kernel,fun i hi => by simp [zero i hi hz]⟩
  have inner_iff (i : Char) (a : i ∈ g) :
      i = 'A' ∨ i = 'E' ∨ i = 'N' ∨ i = 'z' ∨ i = 'K' ∨ i = 'M' ∨ i = '[' := by
    have has : i ∈ ['A','E','N','z','0','K','M','['] := sub a
    simp at has
    grind
  by_cases hn : 'N' ∈ g
  · obtain ⟨noA,noE⟩ := n hn
    by_cases hm : 'M' ∈ g
    · obtain ⟨_,noZ,noK⟩ := m hm
      have ban := special hn (.inl hm)
      refine ⟨['N','M'],by decide +kernel,?_⟩
      intro i hi
      have := inner_iff i hi
      simp
      grind
    by_cases ha : 'z' ∈ g
    · have ban := special hn (.inr ha)
      refine ⟨['N','z','K'],by decide +kernel,?_⟩
      intro i hi
      have := inner_iff i hi
      simp
      grind
    refine ⟨['N','K','['],by decide +kernel,?_⟩
    intro i hi
    have := inner_iff i hi
    simp
    grind
  by_cases hm : 'M' ∈ g
  · obtain ⟨noE,noZ,noK⟩ := m hm
    refine ⟨['A','M','['],by decide +kernel,?_⟩
    intro i hi
    have := inner_iff i hi
    simp
    grind
  refine ⟨['A','E','z','K','['],by decide +kernel,?_⟩
  intro i hi
  have := inner_iff i hi
  simp
  grind

theorem localRules (k : Key Char) :
    (∀ a, Inside (Covering.group k a)) ↔ Distinct k := by
  have lift (s : Char) (hs : s ∈ inner) : s ∈ Covering.group k (k s) := group_iff.mpr ⟨hs,rfl⟩
  constructor
  · intro h
    have zero := (follows (h (k '0'))).1
    have n := (follows (h (k 'N'))).2.1 (lift _ (by decide +kernel))
    have m := (follows (h (k 'M'))).2.2.1 (lift _ (by decide +kernel))
    have last := (follows (h (k 'N'))).2.2.2 (lift _ (by decide +kernel))
    refine ⟨fun s hs eq => ?_,fun eq => n.1 (group_iff.mpr ⟨by decide +kernel,eq⟩),
      fun eq => n.2 (group_iff.mpr ⟨by decide +kernel,eq⟩),
      fun eq => m.1 (group_iff.mpr ⟨by decide +kernel,eq⟩),
      fun eq => m.2.1 (group_iff.mpr ⟨by decide +kernel,eq⟩),
      fun eq => m.2.2 (group_iff.mpr ⟨by decide +kernel,eq⟩),?_⟩
    · have all : ∀ i ∈ "AENzKM[".toList, i ∈ inner ∧ i ≠ '0' := by decide +kernel
      exact (all s hs).2 (zero s (group_iff.mpr ⟨(all s hs).1,eq⟩) (lift _ (by decide +kernel)))
    intro either eq
    apply last _ (group_iff.mpr ⟨by decide +kernel,eq⟩)
    exact either.imp (fun x => group_iff.mpr ⟨by decide +kernel,x.symm⟩)
      (fun x => group_iff.mpr ⟨by decide +kernel,x⟩)
  rintro ⟨zero,n,e,m,z,t,last⟩ a
  apply sufficient (fun _ hi => (group_iff.mp hi).1)
  simp only [Good,group_iff]
  have rest : ∀ s ∈ inner, s ≠ '0' → s ∈ "AENzKM[".toList := by decide +kernel
  grind

end Zodiac.Panel
