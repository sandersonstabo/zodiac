import Zodiac.Runs.Palette
import Zodiac.Runs.Reserve

namespace Zodiac.Runs

open Rotation

set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 2048

variable {t : Trio} {e z : Char} {p : SizeProfile} {m : Layout} {labels : Word}

def initial (t : Trio) (e z : Char) := triple t ++ ['L',e,if e = z then 'J' else z]

def paint (t : Trio) (e z : Char) (m : Layout) (rest : Word) :=
  tint m (decide (e=z)) (initial t e z ++ rest)

theorem assemble {g h : List Word} {a b : Word} (l : fitting p g a) (r : fitting p h b)
    (sep : ∀ x ∈ a, ∀ y ∈ b, x ≠ y) : fitting p (g ++ h) (a ++ b) := by
  obtain ⟨na,sa,la,ha⟩ := l
  obtain ⟨nb,sb,lb,hb⟩ := r
  refine ⟨List.nodup_append.mpr ⟨na,nb,sep⟩,?_,by simp [la,lb],?_⟩
  · intro c hc
    exact (List.mem_append.mp hc).elim (fun x => sa x) (fun x => sb x)
  intro i hi
  simp only [List.mem_range,List.length_append] at hi
  by_cases lt : i < g.length
  · simpa only [pigment,List.getD_eq_getElem?_getD,List.getElem?_append_left lt,
      List.getElem?_append_left (show i < a.length by omega)] using ha i (List.mem_range.mpr lt)
  simpa only [pigment,List.getD_eq_getElem?_getD,List.getElem?_append_right (show g.length ≤ i by omega),
    List.getElem?_append_right (show a.length ≤ i by omega),la] using hb (i-g.length) (List.mem_range.mpr (by omega))

theorem poolProperties (which : older p) :
    (∀ a ∈ singles, p a = 1) ∧ (∀ a ∈ active, 1 ≤ p a) ∧ (∀ a ∈ shared, 2 ≤ p a) ∧
    p 'L' = 3 ∧ p 'O' = 4 ∧ p 'S' = 4 := by
  rcases which with rfl|rfl <;> decide +kernel

theorem initialFit (which : older p) (b : base t) (op : optionPair t e z) :
    fitting p (front (decide (e=z))) (initial t e z) := by
  have valid : active ⊆ Partial.alphabet ∧ singles ⊆ active ∧ 'J' ∉ active ∧
      'L' ∉ singles ∧ 'L' ∈ Partial.alphabet ∧ 'J' ∈ Partial.alphabet := by decide +kernel
  obtain ⟨alpha,s,nj,nl,al,aj⟩ := valid
  obtain ⟨ae,ne⟩ := choice.mp op.1
  obtain ⟨az,nz⟩ := choice.mp op.2.1
  have no : 'L' ∉ triple t := fun h => nl (b.2 h)
  have j : 'J' ∉ triple t := fun h => nj (s (b.2 h))
  have other : e ≠ 'J' := by intro eq; exact nj (eq ▸ ae)
  obtain ⟨one,pos,two,ell,-⟩ := poolProperties which
  have aa := one t.1 (b.2 (by simp [triple]))
  have dd := one t.2.1 (b.2 (by simp [triple]))
  have mm := one t.2.2 (b.2 (by simp [triple]))
  have ez := pos _ ae
  have ze := pos _ az
  refine ⟨?_,?_,by simp [initial,triple,front],?_⟩
  · apply List.nodup_append.mpr
    refine ⟨b.1,?_,?_⟩
    · simp at ne nz
      split <;> simp <;> grind
    intro x hx y hy
    simp at ne nz
    split at hy <;> simp at hy <;> grind
  · intro c hc
    rcases List.mem_append.mp hc with h|h
    · exact alpha (s (b.2 h))
    split at h <;> simp at h <;> rcases h with rfl|rfl|rfl <;> first | assumption | exact alpha ae | exact alpha az
  intro i hi
  change i ∈ [0,1,2,3,4,5] at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  by_cases same : e = z
  · have big := two _ (op.2.2 same)
    rw [decide_eq_true same]
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact aa.symm
    · exact dd.symm
    · exact mm.symm
    · exact ell.symm
    · exact big
    exact Nat.zero_le _
  rw [decide_eq_false same]
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact aa.symm
  · exact dd.symm
  · exact mm.symm
  · exact ell.symm
  · exact ez
  simp only [initial,ite_eq_right same]
  exact ze

theorem printed (m : Layout) (t : Trio) (e z : Char) (labels : Word) :
    z13.map (paint t e z m labels) = spell t e z ∧ run (paint t e z m labels) 10 7 3 := by
  have equal : (paint t e z m labels) 'N' = (paint t e z m labels) '[' := by
    by_cases h : e = z
    · simp only [paint,decide_eq_true h]; rfl
    simp only [paint,decide_eq_false h]; rfl
  constructor
  · by_cases h : e = z
    · subst z; simp only [paint,decide_true,initial,ite_true]; rfl
    simp only [paint,decide_eq_false h,initial,ite_eq_right h]; rfl
  refine ⟨by decide,by decide,?_⟩
  intro i hi
  have c : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases c with rfl|rfl|rfl
  · exact equal
  · rfl
  rfl

end Zodiac.Runs
