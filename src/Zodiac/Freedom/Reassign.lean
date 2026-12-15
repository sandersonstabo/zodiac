import Zodiac.Freedom.Statements

namespace Zodiac.Freedom

open Rotation Misprint

theorem shortCommon {x y : Word} (hx : x.length ≤ 1) (hy : y.Nodup) : Common x y := by
  have copy (c : Word) : copies c 1 = c := by simp [copies]
  match x with
  | [] => exact ⟨y,hy,⟨0,List.nil_infix⟩,⟨1,by rw [copy]; exact List.infix_refl _⟩⟩
  | [a] =>
    by_cases seen : a ∈ y
    · obtain ⟨front,back,eq⟩ := List.mem_iff_append.mp seen
      exact ⟨y,hy,⟨1,front,back,by rw [copy]; simp [eq]⟩,⟨1,by rw [copy]; exact List.infix_refl _⟩⟩
    · exact ⟨a::y,List.nodup_cons.mpr ⟨seen,hy⟩,⟨1,[],y,by rw [copy]; rfl⟩,
        ⟨1,[a],[],by rw [copy]; simp⟩⟩
  | a::b::rest => simp at hx

def poolView (k : Key Char) (pool z : Word) := z.filter fun a => pool.contains (k a)

theorem fitsPool {k l : Key Char} {pool y : Word}
    (nd : (poolView k pool y).Nodup) (inPool : ∀ a, l a ∈ pool → k a ∈ pool)
    {v : Char} (hv : v ∈ pool) : (project l v y).Nodup := by
  have eq : project l v (poolView k pool y) = project l v y := by
    unfold project poolView
    rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    by_cases ha : l a = v
    · simp [ha,inPool a (ha.symm ▸ hv)]
    · simp [ha]
  rw [← eq]
  exact List.filter_sublist.nodup nd

theorem flexible {f : Copy} {k l : Key Char} {p : Placement} {pool : Word}
    (ok : Correct f k p) (uniques : (poolView k pool (long.map f)).Nodup)
    (once : ∀ v ∈ pool, (project k v (short.map f)).length ≤ 1)
    (still : ∀ s ∈ name ++ words p, l (f s.1) = k (f s.1))
    (diff : ∀ a, l a ≠ k a → k a ∈ pool ∧ l a ∈ pool) : Correct f l p := by
  refine ⟨fun s hs => (still _ hs).trans (ok.1 s hs),?_⟩
  intro v
  have old : project l v (short.map f) = project k v (short.map f) := by
    unfold project
    apply List.filter_congr
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have all : ∀ j ∈ short, ∃ c ∈ "ALFREDENEUMAN".toList, (j,c) ∈ name := by decide +kernel
    obtain ⟨c,_,mem⟩ := all i hi
    rw [show l (f i) = k (f i) from still (i,c) (List.mem_append_left _ mem)]
  rw [old]
  by_cases hv : v ∈ pool
  · apply shortCommon (once v hv)
    refine fitsPool uniques ?_ hv
    intro a ha
    by_cases h : l a = k a
    · exact h ▸ ha
    · exact (diff a h).1
  · have same : project l v (long.map f) = project k v (long.map f) := by
      apply List.filter_congr
      intro a _
      by_cases h : l a = k a
      · simp [h]
      · have ne : k a ≠ v := fun e => hv (e ▸ (diff a h).1)
        have ne' : l a ≠ v := fun e => hv (e ▸ (diff a h).2)
        simp [ne,ne']
    rw [same]
    exact ok.2 v

end Zodiac.Freedom
