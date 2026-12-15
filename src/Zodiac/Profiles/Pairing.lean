import Zodiac.Profiles.Subset

namespace Zodiac.Profiles

open Counting

def endpoints (pairs : Edges) := pairs.flatMap fun e => [e.1,e.2]

theorem covered {cells : Cells} {pairs : Edges} {n : Nat} (h : Matching n cells pairs) :
    cells.Perm (endpoints pairs) := by
  induction n generalizing cells pairs with
  | zero =>
    rw [Matching] at h
    rw [h.1,h.2]
    exact .nil
  | succ n ih =>
    cases cells with
    | nil => exact False.elim h
    | cons a xs =>
      rw [Matching] at h
      obtain ⟨b,hb,tail,m,rfl⟩ := h
      exact List.Perm.cons a ((List.perm_cons_erase hb).trans (List.Perm.cons b (ih m)))

theorem paired {cells : Cells} (n : Nat) (h : cells.Nodup) (len : cells.length = 2*n) :
    Size (Matching n cells) (ways n) := by
  induction n generalizing cells with
  | zero =>
    have e : cells = [] := by simpa using len
    subst cells
    exact (Size.single []).transport (fun y => by simp [Matching,eq_comm])
  | succ n ih =>
    cases cells with
    | nil => simp at len
    | cons a xs =>
      obtain ⟨_,nd⟩ := List.nodup_cons.mp h
      have width : xs.length = 2*n+1 := by simp only [List.length_cons] at len; omega
      let F := fun b (pairs : Edges) => ∃ tail, Matching n (xs.erase b) tail ∧ (a,b)::tail = pairs
      have part : ∀ b ∈ xs, Size (F b) (ways n) := by
        intro b hb
        have length : (xs.erase b).length = 2*n := by
          rw [List.length_erase_of_mem hb,width]
          omega
        exact (ih (nd.erase b) length).image (List.cons (a,b))
          (fun _ _ _ _ e => (List.cons.inj e).2)
      have disjoint : ∀ b ∈ xs, ∀ c ∈ xs, ∀ z, F b z → F c z → b = c := by
        rintro b _ c _ z ⟨x,_,rfl⟩ ⟨y,_,e⟩
        exact (Prod.mk.inj (List.cons.inj e).1).2.symm
      have r := Size.constant nd F part disjoint
      rw [width] at r
      exact r

theorem same {cells a b : Cells} {p : Nat} {edges : Edges} (d : cells.Nodup)
    (left : a.Sublist cells) (right : b.Sublist cells)
    (e : Matching p a edges) (f : Matching p b edges) : a = b := by
  have pm := (covered e).trans (covered f).symm
  have filt : cells.filter a.contains = cells.filter b.contains := by
    apply List.filter_congr
    intro i _
    simp [pm.mem_iff]
  rw [selected left d,selected right d] at filt
  exact filt

theorem submatching (cells : Cells) (d : cells.Nodup) (p : Nat) :
    Size (fun es => ∃ xs, Pick cells (2*p) xs ∧ Matching p xs es)
      (combinations cells.length (2*p) * ways p) := by
  exact fiber (choose cells d _) (Matching p)
    (fun _ h => paired p (h.1.nodup d) h.2)
    (fun _ ha _ hb _ => same d ha.1 hb.1)

end Zodiac.Profiles
