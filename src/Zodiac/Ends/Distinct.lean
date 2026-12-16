import Zodiac.Ends.Exchanges

namespace Zodiac.Ends

open Rotation Marginal Counting

theorem disjointLists {α β : Type} (xs : List α) (f : α → List β) (g : β → α)
    (h : xs.Nodup) (nd : ∀ x ∈ xs, (f x).Nodup)
    (inv : ∀ x ∈ xs, ∀ y ∈ f x, g y = x) : (xs.flatMap f).Nodup := by
  rw [List.Nodup,List.pairwise_flatMap]
  refine ⟨nd,List.Pairwise.imp_of_mem ?_ h⟩
  intro a b ha hb ne y hy z hz eq
  subst z
  exact ne ((inv _ ha _ hy).symm.trans (inv _ hb _ hz))

theorem inserted (x : Char) (s t : Word) (hx : x ∉ s) (ht : t ∈ inserts x s) : t.erase x = s ∧ x ∈ t := by
  induction s generalizing t with
  | nil =>
    have e := List.mem_singleton.mp ht
    subst t
    exact ⟨by simp,by simp⟩
  | cons c cs ih =>
    obtain ⟨ne,rest⟩ := not_or.mp (mt List.mem_cons.mpr hx)
    rcases List.mem_cons.mp ht with rfl|h
    · exact ⟨List.erase_cons_head _ _,by simp⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    obtain ⟨eq,mem⟩ := ih u rest hu
    refine ⟨?_,List.mem_cons.mpr (.inr mem)⟩
    rw [List.erase_cons_tail (by simpa using (Ne.symm ne)),eq]

theorem insertND (x : Char) (s : Word) (hx : x ∉ s) : (inserts x s).Nodup := by
  induction s with
  | nil => simp [inserts]
  | cons c cs ih =>
    obtain ⟨ne,rest⟩ := not_or.mp (mt List.mem_cons.mpr hx)
    rw [inserts,List.nodup_cons]
    refine ⟨?_,ndMap (ih rest) (fun _ _ _ _ h => (List.cons.inj h).2)⟩
    intro h
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp h
    exact ne (List.cons.inj eq).1.symm

theorem grouped (x : Char) (ss : List Word) (nd : ss.Nodup) (hx : ∀ s ∈ ss, x ∉ s) :
    (ss.flatMap (inserts x)).Nodup :=
  disjointLists ss _ (fun t => t.erase x) nd
    (fun _ h => insertND _ _ (hx _ h)) (fun s h t ht => (inserted x s t (hx _ h) ht).1)

end Zodiac.Ends
