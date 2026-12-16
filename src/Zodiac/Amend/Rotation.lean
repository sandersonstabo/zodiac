import Zodiac.Amend.Allocation

namespace Zodiac.Amend

open Rotation Runs Counting Window Inverse Terms Projection
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 58000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

namespace Form

variable {u : Form} {q d : Char} {i₁ i₂ : Nat} {hasH : Bool}

theorem chunkCounts (u : Form) (k : Key Char) (q a : Char) :
    (u.chunk k q).count a = u.inside.count a + hidden k a + [q].count a + [k 'A'].count a := by
  simp only [chunk,inside,hidden,List.count_cons,List.count_nil]
  omega

theorem segmentCounts (u : Form) (k : Key Char) (q a : Char) (eq : a ≠ q) :
    (u.segment k q).count a = u.common.count a + hidden k a + 2 * [k 'A'].count a := by
  simp only [segment,common,List.count_append,chunkCounts,List.count_eq_zero_of_not_mem
    (show a ∉ [q] by simp [eq]),List.count_cons,List.count_nil,beq_iff_eq]
  omega

theorem finishCounts (u : Form) (k : Key Char) (extend : Bool) (a d : Char)
    (ne : a ≠ 'E') (out : a ≠ d) (no : a ∉ [k 'E',k 'N',k 'z',k '0',k 'K']) :
    (u.finish k extend d).count a = 0 := by
  apply List.count_eq_zero_of_not_mem
  cases extend <;> cases h : u.far <;> simp [finish,ending,h] at * <;> grind

theorem regularFor (h : u.ready pad extend k q i₁ i₂ hasH) (out : u.nine ≠ d)
    (pq : p q = small pad q) (pa : p (k 'A') = firstSize (k 'A')) (pn : p u.nine = firstSize u.nine) :
    cycles p (u.assemble k extend q d) := by
  obtain ⟨b,_,s,_,rel,_,aq,nq,insideQ,_⟩ := h
  have no : k 'A' ∉ [k 'N',k '0',k 'K',k 'E',k 'z',k 'M',k '['] :=
    (List.nodup_cons.mp b.1.2.1).1
  have empty : hidden k (k 'A') = 0 := List.count_eq_zero_of_not_mem (by simp at no ⊢;grind)
  have ac : (u.segment k q).count (k 'A') = p (k 'A') := by
    rw [segmentCounts _ _ _ _ aq,empty,List.count_singleton_self,pa]
    simpa using s.2.2.2.1
  have insideO : (u.chunk k q).count q = p q := by
    rw [chunkCounts,rel.2.1,List.count_singleton_self,
      List.count_eq_zero_of_not_mem (show q ∉ [k 'A'] by simp [Ne.symm aq]),Nat.add_zero,pq,insideQ]
  have nn : (u.segment k q).count u.nine = p u.nine ∧
      u.nine ∉ [k 'E',k 'N',k 'z',k '0',k 'K'] := by
    by_cases link : u.nine = k 'A'
    · rw [link]
      exact ⟨ac,by simp at no ⊢;grind⟩
    obtain ⟨root,usage⟩ := rel.2.2.1 link
    change u.nine ∉ [k 'A',k 'N',k '0',k 'K',k 'E',k 'z'] at root
    rw [segmentCounts _ _ _ _ nq,usage,List.count_eq_zero_of_not_mem
      (show u.nine ∉ [k 'A'] by simp [link]),pn]
    simp at root
    exact ⟨by simpa using s.2.2.2.2 link,by simp;grind⟩
  have ne : u.nine ≠ 'E' := fun eq => (by decide +kernel : 'E' ∉ long) (eq ▸ s.1)
  intro pair mem
  simp only [Inverse.pairs,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · change 0 + p (k 'A') = (u.segment k q).count (k 'A')
    rw [ac,Nat.zero_add]
  · change [k 'A'].count u.nine + p u.nine =
      (u.segment k q ++ [k 'A'] ++ u.finish k extend d).count u.nine
    rw [List.count_append,List.count_append,nn.1,finishCounts _ _ _ _ _ ne out nn.2,Nat.add_zero,Nat.add_comm]
  change ([k 'A',u.nine] ++ u.beginWord).count q + p q =
    ([k 'A',u.nine] ++ u.beginWord ++ u.chunk k q).count q
  simp only [List.count_append,insideO]

theorem simultaneousWith (h : u.ready pad extend k q i₁ i₂ hasH) (out : u.nine ≠ d)
    (spare : d ∈ Partial.alphabet) (capacity : ∀ c, (u.family k extend q d).count c ≤ sharedSize pad c) :
    simultaneous pad extend (z13.map k) (u.assemble k extend q d) := by
  obtain ⟨short,start,emit,read⟩ := u.intact k extend q d
  have clean : simple (u.writeKey k extend q d) := simpleOf (by rw [short];exact h.1.1.2.1)
  obtain ⟨_,one,two⟩ := sizes pad h.1.2
  obtain ⟨_,three,four⟩ := sizes pad h.2.2.1.1
  refine ⟨_,⟨?_,clean,makesRun start,emit⟩,read,?_⟩
  · intro c hc
    apply labels h spare
    rw [← plan]
    exact List.mem_map_of_mem (f := u.writeKey k extend q d) ((show z13 ++ z32 ⊆ planOrder by decide +kernel) hc)
  apply (fitsBoth clean pad).mpr
  have eq : small pad q = large pad q := h.2.2.2.2.2.2.2.2.2.1
  rw [read]
  refine ⟨regularFor h out rfl one three,regularFor h out eq.symm two four,?_⟩
  intro c
  rw [(shuffled.map _).count_eq c,plan]
  exact capacity c

theorem simultaneousForm (h : u.ready pad extend k q i₁ i₂ hasH) (z : reserve k d) :
    simultaneous pad extend (z13.map k) (u.assemble k extend q d) :=
  simultaneousWith h (skips z (pad := pad) (.inr h.2.2.1.1)).1
    ((roomCommon pad).2.2.2.1 ((poolFacts pad).1 z.1)) (validFamily h z)

end Form

end Zodiac.Amend
