import Zodiac.Ends.Seven

namespace Zodiac.Ends

open Rotation Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem different : seven.Nodup := by
  have nd : insertsN.Nodup := by decide +kernel
  have free : ∀ s ∈ insertsN, 'M' ∉ s := by decide +kernel
  have free' : ∀ s ∈ variantsM, 'K' ∉ s := by decide +kernel
  have prior : variantsM.Nodup :=
    disjointLists _ _ (fun s => s.erase 'M') nd
      (fun s h => insertND _ _ (free s h))
      (fun s h t k => (inserted _ _ _ (free s h) k).1)
  exact disjointLists _ _ (fun s => s.erase 'K') prior
    (fun s h => insertND _ _ (free' s h))
    (fun s h t k => (inserted _ _ _ (free' s h) k).1)

theorem inSeven (x : Word) (h : x.Perm "KMNN000".toList) : x ∈ seven := by
  have a : 'K' ∈ x := h.mem_iff.mpr (by decide +kernel)
  have m : (x.erase 'K').Perm "MNN000".toList := h.erase 'K'
  have b : 'M' ∈ x.erase 'K' := m.mem_iff.mpr (by decide +kernel)
  have n : ((x.erase 'K').erase 'M').Perm "NN000".toList := m.erase 'M'
  have c : 'N' ∈ (x.erase 'K').erase 'M' := n.mem_iff.mpr (by decide +kernel)
  have z : (((x.erase 'K').erase 'M').erase 'N').Perm "N000".toList := n.erase 'N'
  have d : 'N' ∈ ((x.erase 'K').erase 'M').erase 'N' := z.mem_iff.mpr (by decide +kernel)
  have eq : ((((x.erase 'K').erase 'M').erase 'N').erase 'N') = ['0','0','0'] :=
    List.perm_replicate.mp (show List.Perm _ (List.replicate 3 '0') from z.erase 'N')
  have start := reinsert 'N' _ d
  rw [eq] at start
  have twice := List.mem_eraseDups.mpr
    (show (x.erase 'K').erase 'M' ∈ (inserts 'N' ['0','0','0']).flatMap (inserts 'N')
      from List.mem_flatMap.mpr ⟨_,start,reinsert 'N' _ c⟩)
  exact List.mem_flatMap.mpr ⟨_,List.mem_flatMap.mpr ⟨_,twice,reinsert 'M' _ b⟩,reinsert 'K' _ a⟩

theorem countsPut (s : Word) (h : s.length = 7) (a : Char) :
    (putSeven s).count a = s.count a + "AEz[AM".toList.count a := by
  cases s with | nil => simp at h | cons b s =>
  cases s with | nil => simp at h | cons c s =>
  cases s with | nil => simp at h | cons d s =>
  cases s with | nil => simp at h | cons e s =>
  cases s with | nil => simp at h | cons f s =>
  cases s with | nil => simp at h | cons g s =>
  cases s with | nil => simp at h | cons h s =>
  have hs : s = [] := List.length_eq_zero_iff.mp (by simpa using h)
  subst s
  rw [show "AEz[AM".toList = ['A','E','z','[','A','M'] by decide +kernel]
  simp only [putSeven,List.count_cons,List.count_nil]
  omega

theorem freeCounts {s : Word} (h : s.length = 7) (p : (putSeven s).Perm z13) : s ∈ seven := by
  have witness : (putSeven "KMNN000".toList).Perm z13 := by decide +kernel
  apply inSeven
  apply List.perm_iff_count.mpr
  intro a
  have u := p.count_eq a
  have v := witness.count_eq a
  rw [countsPut s h] at u
  rw [countsPut _ rfl] at v
  omega

theorem insideSeven (x : Word) (h : exactInput x) : chooseSeven x ∈ seven ∧ putSeven (chooseSeven x) = x := by
  obtain ⟨r,t⟩ := h
  obtain ⟨_,⟨openX,endX⟩,z,hook,_⟩ := fixedEdges t
  have p := t.1
  have len : x.length = 13 := p.length_eq
  suffices e : putSeven (chooseSeven x) = x by
    rw [←e] at p
    exact ⟨freeCounts rfl p,e⟩
  cases x with | nil => simp at len | cons a x =>
  cases x with | nil => simp at len | cons b x =>
  cases x with | nil => simp at len | cons c x =>
  cases x with | nil => simp at len | cons d x =>
  cases x with | nil => simp at len | cons e x =>
  cases x with | nil => simp at len | cons f x =>
  cases x with | nil => simp at len | cons g x =>
  cases x with | nil => simp at len | cons h x =>
  cases x with | nil => simp at len | cons i x =>
  cases x with | nil => simp at len | cons j x =>
  cases x with | nil => simp at len | cons k x =>
  cases x with | nil => simp at len | cons l x =>
  cases x with | nil => simp at len | cons m x =>
  have empty : x = [] := List.length_eq_zero_iff.mp (by simpa using len)
  subst x
  change [a,b] = ['A','E'] at openX
  change [l,m] = ['A','M'] at endX
  change d = 'z' at z
  change k = '[' at hook
  simp only [List.cons.injEq,and_true] at openX endX
  obtain ⟨rfl,rfl⟩ := openX
  obtain ⟨rfl,rfl⟩ := endX
  subst d
  subst k
  rfl

end Zodiac.Ends
