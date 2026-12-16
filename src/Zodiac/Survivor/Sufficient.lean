import Zodiac.Survivor.Necessary

namespace Zodiac.Survivor

open Rotation Runs Window Overlap
open Inverse (atPos)
open Visible (Triple)

set_option maxRecDepth 32768
set_option maxHeartbeats 72000000
set_option synthInstance.maxSize 4096

variable {w u v t x y : Word} {a b c : Char} {k : Key Char} {i j n : Nat} {d : Bool} {q : Triple}

theorem typed (h : domain q) (e : pins k q) : alphabetic k := by
  intro c m
  rw [e _ m]
  rcases sites c m with s|rfl|rfl|rfl
  · have same : fill q c = witness c := known (decoded q) s ('B','J','K')
    rw [same]
    exact (by decide +kernel : ∀ b ∈ tape, witness b ∈ Partial.alphabet) c s
  · exact (by decide +kernel : adjacent ⊆ Partial.alphabet) h.1
  · exact (by decide +kernel : unused ⊆ Partial.alphabet) h.2.1
  exact (by decide +kernel : options ⊆ Partial.alphabet) h.2.2.1

def trial (a : Char) (f g r : Bool) : Key Char :=
  fill (if f then a else ' ',if g then a else ' ',if r then a else ' ')

def passes (x y : Word) (k : Key Char) (a : Char) :=
  let cycle := project k a (y ++ x).eraseDups
  cycle.Nodup ∧ List.IsInfix (project k a x) (copies cycle 4) ∧
    List.IsInfix (project k a y) (copies cycle 4)

instance (x y : Word) (k : Key Char) (a : Char) : Decidable (passes x y k a) := by
  unfold passes
  infer_instance

def compare := [(z13,tape),(folded,tape),(z13,z32)]

theorem checked : ∀ p ∈ compare, ∀ a ∈ Partial.alphabet, ∀ f ∈ [true,false],
    ∀ g ∈ [true,false], ∀ r ∈ [true,false], (f → a ∈ adjacent) → (g → a ∈ unused) →
    (r → a ∈ options) → (f → ¬ g) → (g → ¬ r) → passes p.1 p.2 (trial a f g r) a := by
  decide +kernel

theorem validTrial (p : (x,y) ∈ compare) (h : domain q) (u : a ∈ Partial.alphabet) :
    passes x y (trial a (q.1 == a) (q.2.1 == a) (q.2.2 == a)) a := by
  have b (t : Bool) : t ∈ [true,false] := by cases t <;> simp
  apply checked _ p _ u _ (b _) _ (b _) _ (b _)
  · exact fun e => eq_of_beq e ▸ h.1
  · exact fun e => eq_of_beq e ▸ h.2.1
  · exact fun e => eq_of_beq e ▸ h.2.2.1
  · exact fun e r => h.2.2.2.1 ((eq_of_beq e).trans (eq_of_beq r).symm)
  exact fun e r => h.2.2.2.2 ((eq_of_beq e).trans (eq_of_beq r).symm)

theorem copy (e : pins k q) (u : a ∈ Partial.alphabet) (m : x ⊆ z13 ++ z32) :
    project k a x = project (trial a (q.1 == a) (q.2.1 == a) (q.2.2 == a)) a x := by
  have v : ' ' ∉ Partial.alphabet := by decide +kernel
  have p : ' ' ≠ a := fun h => v (h.symm ▸ u)
  apply List.filter_congr
  intro c r
  rw [e c (m r)]
  rcases sites c (m r) with s|rfl|rfl|rfl
  · unfold trial
    rw [known (decoded q) s (if q.1 == a then a else ' ',if q.2.1 == a then a else ' ',if q.2.2 == a then a else ' ')]
  all_goals simp [trial,fill,p]

theorem cycles (h : domain q) (e : pins k q) (t : (x,y) ∈ compare) : joint x y k := by
  have r : x ⊆ z13 ++ z32 ∧ y ⊆ z13 ++ z32 :=
    (by decide +kernel : ∀ p ∈ compare, p.1 ⊆ z13 ++ z32 ∧ p.2 ⊆ z13 ++ z32) (x,y) t
  intro a
  by_cases u : a ∈ Partial.alphabet
  · rw [copy e u r.1,copy e u r.2]
    obtain ⟨n,f,g⟩ := validTrial t h u
    exact ⟨_,n,⟨4,f⟩,⟨4,g⟩⟩
  have l (w : Word) (s : w ⊆ z13 ++ z32) : project k a w = [] := by
    rw [project,List.filter_eq_nil_iff]
    intro d m
    have no : k d ≠ a := fun eq => u (eq ▸ typed h e d (s m))
    simp [no]
  rw [l x r.1,l y r.2]
  exact ⟨[],.nil,⟨0,List.nil_infix⟩,⟨0,List.nil_infix⟩⟩

theorem sufficient (h : domain q) (e : pins k q) : strong k := by
  refine ⟨typed h e,?_,?_,cycles h e (by decide +kernel),cycles h e (by decide +kernel),
    cycles h e (by decide +kernel)⟩
  · rw [← decoded q]
    exact List.map_inj_left.mpr fun c m => e c ((by decide +kernel : tape ⊆ z13 ++ z32) m)
  rw [← original q]
  exact List.map_inj_left.mpr fun c m => e c (List.mem_append_right _ m)

theorem robust : Robust := by
  intro k
  constructor
  · intro t
    exact sufficient (necessary t).1 (necessary t).2
  exact fun h => ⟨h.1,h.2.1,z13,by decide +kernel,h.2.2.2.1⟩

theorem domains : Domains := by
  intro k
  exact ⟨necessary,fun ⟨h,e⟩ => (robust k).mpr (sufficient h e)⟩

end Zodiac.Survivor
