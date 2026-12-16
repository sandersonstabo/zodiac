import Zodiac.Window.Statements
import Zodiac.Runs.Twelve
import Zodiac.Runs.Reserve

namespace Zodiac.Window

open Rotation Runs Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {x v : Word}

theorem limit : Limit := by
  intro α _ f h r
  have q : f '0' = f '9' := r.2.2 6 (by decide)
  exact longSeparation h (by decide +kernel : '0' ∈ z13 ++ z32)
    (by decide +kernel : blocked '9' '0') q.symm

theorem signsSeen (a : Char) : a ∈ signs ↔ a ∈ z13 := by
  change a ∈ ['A','N','0','K','E','z','M','['] ↔ a ∈ ['A','E','N','z','0','K','0','M','0','[','N','A','M']
  simp only [List.mem_cons,List.not_mem_nil]
  grind

theorem agrees {l : Key Char} (h : z13.map k = z13.map l) : signs.map k = signs.map l := by
  apply List.map_congr_left
  intro c hc
  exact List.map_inj_left.mp h c ((signsSeen _).mp hc)

theorem asReduced (s : simple k) (h : fits k p) : reduced k :=
  ⟨s,by
    intro a
    obtain ⟨w,h,_,x,y⟩ := h a
    exact ⟨w,h,x,y⟩⟩

theorem seenOnWheel {a c : Char} {w : Word} (u : Fragment w (project k a z13.eraseDups))
    (v : Fragment w (project k a z32)) (mem : c ∈ z13 ++ z32) (eq : k c = a) : c ∈ w := by
  rcases List.mem_append.mp mem with x|y
  · exact mem_fragment u (List.mem_filter.mpr ⟨List.mem_eraseDups.mpr x,decide_eq_true eq⟩)
  exact mem_fragment v (List.mem_filter.mpr ⟨y,decide_eq_true eq⟩)

theorem available (h : fits k p) (c : Char) (hc : c ∈ z13 ++ z32) : 0 < p (k c) := by
  obtain ⟨w,_,l,u,v⟩ := h (k c)
  rw [← l]
  exact List.length_pos_of_mem (seenOnWheel u v hc rfl)

theorem double (h : fits k p) {c d : Char} (hc : c ∈ z13 ++ z32) (hd : d ∈ z13 ++ z32)
    (ne : c ≠ d) (equal : k c = k d) : 2 ≤ p (k c) := by
  obtain ⟨w,_,l,u,v⟩ := h (k c)
  have nd : [c,d].Nodup := by simp [ne]
  rw [← l]
  exact nd.length_le_of_subset (List.cons_subset.mpr ⟨seenOnWheel u v hc rfl,
    by simpa using seenOnWheel u v hd equal.symm⟩)

theorem allowed (pad : Bool) (a : Char) (ha : a ∈ Partial.alphabet) :
    (a ∈ useBoth pad ↔ 0 < small pad a ∧ 0 < large pad a) ∧
    (a ∈ multiple ↔ 2 ≤ small pad a ∧ 2 ≤ large pad a) ∧
    (a ∈ lone pad ↔ small pad a = 1 ∧ large pad a = 1) ∧
    (a ∈ long ↔ 2 ≤ small pad a ∧ small pad a = large pad a) := by
  revert a
  cases pad <;> decide +kernel

theorem twoFor (hw : witness k extend x) (h : fits k p) :
    ∀ a ∈ (signs.map k).take (leadingCount extend), 2 ≤ p a := by
  have ac : k 'A' = k 'C' := hw.2.2.1.2.2 0 (by cases extend <;> decide +kernel)
  have nl : k 'N' = k 'L' := hw.2.2.1.2.2 2 (by cases extend <;> decide +kernel)
  have zp : k '0' = k 'P' := hw.2.2.1.2.2 4 (by cases extend <;> decide +kernel)
  have use : ∀ c ∈ signs, ∀ d ∈ "CLPW".toList, k c = k d → 2 ≤ p (k c) := by
    intro c hc d hd
    have s : ∀ d ∈ "CLPW".toList, d ∈ z32 ∧ d ∉ signs := by decide +kernel
    exact double h (List.mem_append_left _ ((signsSeen c).mp hc))
      (List.mem_append_right _ (s d hd).1) (by rintro rfl; exact (s c hd).2 hc)
  have a := use _ (by decide +kernel) _ (by decide +kernel) ac
  have n := use _ (by decide +kernel) _ (by decide +kernel) nl
  have z := use _ (by decide +kernel) _ (by decide +kernel) zp
  cases extend
  · change ∀ s ∈ [k 'A',k 'N',k '0'], 2 ≤ p s
    simp [a,n,z]
  have kw : k 'K' = k 'W' := hw.2.2.1.2.2 5 (by decide +kernel)
  have w := use _ (by decide +kernel) _ (by decide +kernel) kw
  change ∀ s ∈ [k 'A',k 'N',k '0',k 'K'], 2 ≤ p s
  simp [a,n,z,w]

theorem needed {l : Key Char} (hw : witness k extend x) (hv : witness l extend x)
    (one : fits k (small pad)) (two : fits l (large pad)) : basic pad extend (signs.map k) := by
  have eq := agrees (hw.2.2.2.trans hv.2.2.2.symm)
  have typed : ∀ a ∈ signs.map k, a ∈ Partial.alphabet := by
    intro a ha
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    exact hw.1 s (List.mem_append_left _ ((signsSeen s).mp hs))
  refine ⟨by rw [List.length_map]; rfl,ndMap (by decide +kernel) ?_,?_,?_⟩
  · exact fun a ha b hb => hw.2.1 a ((signsSeen a).mp ha) b ((signsSeen b).mp hb)
  · intro a ha
    apply (allowed pad _ (typed _ ha)).1.mpr
    constructor
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
      exact available one _ (List.mem_append_left _ ((signsSeen s).mp hs))
    rw [eq] at ha
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    exact available two _ (List.mem_append_left _ ((signsSeen s).mp hs))
  intro a ha
  apply (allowed pad _ (typed _ (List.take_subset _ _ ha))).2.1.mpr
  exact ⟨twoFor hw one _ ha,twoFor hv two _ (eq ▸ ha)⟩

theorem variableUpper : separate pad extend x → accepts (basic pad extend) x := by
  rintro ⟨⟨k,hw,one⟩,⟨l,hv,two⟩⟩
  exact ⟨k,needed hw hv one two,hw.2.2.2⟩

end Zodiac.Window
