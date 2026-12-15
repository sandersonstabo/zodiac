import Zodiac.Placement.Statements
import Zodiac.Clues.Masks

namespace Zodiac.Placement

open Rotation Clues

def evidence (a b : Word) (p : Offset) := place a b p.1 p.2

theorem everyWord (xs w : Word) (k : Key Char) (h : w.length ≤ xs.length)
    (matchAll : Matches k (xs.zip w)) : (xs.map k).take w.length = w := by
  induction w generalizing xs with
  | nil => simp
  | cons a w ih =>
    cases xs with
    | nil => simp at h
    | cons b xs =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at h
      simp only [Matches,List.zip_cons_cons,List.forall_mem_cons] at matchAll
      simp [matchAll.1,ih xs h matchAll.2]

theorem equivalent (a b : Word) (p : Offset) (j : Key Char) (fits : Fits a b p) :
    Reads a b p j ↔ Matches j (evidence a b p) := by
  constructor
  · rintro ⟨l,r⟩ m hm
    exact (List.mem_append.mp hm).elim (placed j a p.1 l m) (placed j b _ r m)
  · intro h
    unfold Fits at fits
    unfold Reads
    rw [← List.map_drop,← List.map_drop]
    exact ⟨everyWord _ _ _ (by rw [List.length_drop];omega)
        (fun m hm => h m (List.mem_append_left _ hm)),
      everyWord _ _ _ (by rw [List.length_drop];omega)
        (fun m hm => h m (List.mem_append_right _ hm))⟩

def lookup (m : Mask) (c : Char) : Char :=
  match m with
  | [] => 'A'
  | (d,a)::xs => if c = d then a else lookup xs c

theorem lookup_eq {j : Key Char} {m : Mask} {c a : Char} (h : Matches j m) (member : (c,a) ∈ m) :
    lookup m c = j c := by
  induction m with
  | nil => contradiction
  | cons p m ih =>
    obtain ⟨d,b⟩ := p
    change ∀ q ∈ (d,b)::m, j q.1 = q.2 at h
    by_cases same : c = d
    · subst c
      rw [lookup,ite_eq_left rfl]
      exact (h (d,b) (by simp)).symm
    · rw [lookup,ite_eq_right same]
      exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
        ((List.mem_cons.mp member).resolve_left (fun eq => same (congrArg Prod.fst eq)))

def Independent (m : Mask) := ∀ r ∈ m, r.1 ∉ z13 ∧ lookup m r.1 = r.2

instance (m : Mask) : Decidable (Independent m) := by unfold Independent; infer_instance

theorem detached {m : Mask} {j : Key Char} (miss : ∀ r ∈ m, r.2 ≠ 'Z')
    (agrees : ∀ c ∈ z13, j c = 'Z') (valid : Matches j m) : Independent m := by
  intro r hr
  constructor
  · intro hc
    exact miss r hr ((valid _ hr).symm.trans (agrees _ hc))
  · exact (lookup_eq (c := r.1) (a := r.2) valid hr).trans (valid _ hr)

theorem criterion (a b : Word) (p : Offset) (miss : ∀ r ∈ evidence a b p, r.2 ≠ 'Z') :
    (Universal a b p ↔ Extends a b p (fun _ => 'Z')) ∧
    (Universal a b p ↔ Fits a b p ∧ Independent (evidence a b p)) := by
  have one : Universal a b p → Extends a b p (fun _ => 'Z') := fun h => h _
  have two : Extends a b p (fun _ => 'Z') → Fits a b p ∧ Independent (evidence a b p) := by
    rintro ⟨fits,j,agree,reads⟩
    exact ⟨fits,detached miss agree ((equivalent _ _ _ _ fits).mp reads)⟩
  have three : Fits a b p ∧ Independent (evidence a b p) → Universal a b p := by
    rintro ⟨fits,free⟩ k
    let j := fun c => if c ∈ z13 then k c else lookup (evidence a b p) c
    refine ⟨fits,j,fun c h => ite_eq_left h,(equivalent _ _ _ _ fits).mpr ?_⟩
    intro r hr
    exact (ite_eq_right (free r hr).1).trans (free r hr).2
  exact ⟨⟨one,three ∘ two⟩,⟨two ∘ one,three⟩⟩

end Zodiac.Placement
