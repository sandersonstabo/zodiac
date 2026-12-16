import Zodiac.Runs.Support

namespace Zodiac.Runs

open Rotation Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

def bases : List Trio := (singles.flatMap fun a => singles.flatMap fun d =>
  singles.map fun m => (a,d,m)).filter fun t => decide (base t)

theorem inBases (t : Trio) : t ∈ bases ↔ base t := by
  rw [bases,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  exact List.mem_flatMap.mpr ⟨t.1,h.2 (by simp [triple]),List.mem_flatMap.mpr
    ⟨t.2.1,h.2 (by simp [triple]),List.mem_map.mpr ⟨t.2.2,h.2 (by simp [triple]),rfl⟩⟩⟩

theorem baseTable : bases.Nodup ∧ bases.length = 24 ∧ shared.Nodup ∧ shared.length = 9 ∧
    ∀ t ∈ bases, (candidates t).Nodup ∧ (candidates t).length = 17 ∧
      (stock t).Nodup ∧ (stock t).length = 3 ∧
      stock t ⊆ candidates t ∧ shared ⊆ candidates t := by decide +kernel

theorem decodeSpell {a b : Trio} {e z f g : Char}
    (h : spell a e z = spell b f g) : a = b ∧ e = f ∧ z = g := by
  simp only [spell,List.cons.injEq] at h
  exact ⟨Prod.ext h.1 (Prod.ext h.2.2.2.2.1 h.2.2.2.2.2.2.2.1),h.2.1,h.2.2.2.1⟩

def unmerged (t : Trio) (pool x : Word) :=
  ∃ e ∈ pool, ∃ z ∈ pool, e ≠ z ∧ spell t e z = x

theorem unmergedSize (t : Trio) (pool : Word) (nd : pool.Nodup) :
    Size (unmerged t pool) (pool.length * (pool.length-1)) := by
  let sectionAt (e : Char) (x : Word) := ∃ z ∈ pool, e ≠ z ∧ spell t e z = x
  apply Size.constant nd sectionAt
  · intro e he
    have part : Size (fun z => z ∈ pool.erase e) (pool.length-1) :=
      ⟨_,nd.erase e,List.length_erase_of_mem he,fun _ => Iff.rfl⟩
    apply (part.image (spell t e) (fun _ _ _ _ h => (decodeSpell h).2.2)).transport
    intro x
    simp only [sectionAt,nd.mem_erase_iff]
    grind
  rintro e he f hf y ⟨z,_,_,rfl⟩ ⟨g,_,_,eq⟩
  exact (decodeSpell eq.symm).2.1

def allAt (t : Trio) (x : Word) := ∃ e z, optionPair t e z ∧ spell t e z = x

theorem optionsSize (t : Trio) (ht : t ∈ bases) : Size (allAt t) 281 := by
  obtain ⟨-,_,nd,len,all⟩ := baseTable
  obtain ⟨ndc,lenc,_,_,_,inPool⟩ := all t ht
  have first := unmergedSize t (candidates t) ndc
  rw [lenc] at first
  have pool : Size (fun z => z ∈ shared) 9 := ⟨shared,nd,len,fun _ => Iff.rfl⟩
  have second := pool.image (fun e => spell t e e)
    (fun _ _ _ _ eq => (decodeSpell eq).2.1)
  have combined := first.union second (by
    rintro x ⟨e,_,z,_,ne,rfl⟩ ⟨v,_,eq⟩
    obtain ⟨-,rfl,rfl⟩ := decodeSpell eq
    exact ne rfl)
  apply combined.transport
  intro x
  constructor
  · rintro (⟨e,he,z,hz,ne,rfl⟩|⟨e,he,rfl⟩)
    · exact ⟨e,z,⟨he,hz,fun eq => (ne eq).elim⟩,rfl⟩
    exact ⟨e,e,⟨inPool he,inPool he,fun _ => he⟩,rfl⟩
  rintro ⟨e,z,⟨he,hz,h⟩,rfl⟩
  by_cases same : e = z
  · subst z
    exact .inr ⟨_,h rfl,rfl⟩
  exact .inl ⟨_,he,_,hz,same,rfl⟩

theorem possibleSize : Size possible 6744 := by
  have count := Size.constant baseTable.1 allAt optionsSize (by
    rintro a _ b _ _ ⟨e,z,_,rfl⟩ ⟨f,g,_,eq⟩
    exact (decodeSpell eq.symm).1)
  rw [baseTable.2.1] at count
  apply count.transport
  intro x
  simp only [inBases,possible,allAt]
  grind

end Zodiac.Runs
