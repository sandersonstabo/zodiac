import Zodiac.Alternatives.Examples

namespace Zodiac.Alternatives

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

abbrev Pins := List (Char × Char)

def name (c : Char) := if c = 'C' then 'A' else if c = 'L' then 'N' else if c = 'P' then '0' else c
def require (i : Nat) (w : Word) : Pins := ((z32.drop i).map name).zip w
def consistent (k : Key Char) (t : Pins) := ∀ e ∈ t, k e.1 = e.2
def consult : Pins → Char → Char
  | [],_ => ' '
  | (s,a)::rest,t => if t = s then a else consult rest t
def partialKey (t : Pins) : Key Char := fun c => consult t (name c)
def includes (l k : Key Char) := ∀ s, l s = ' ' ∨ l s = k s
def visible (k : Key Char) (w : Word) := (w.map k).filter (· != ' ')

theorem renamed (h : witness k extend x) (c : Char) : k (name c) = k c := by
  obtain ⟨u,v,w,_⟩ := Inverse.starts h
  unfold name
  split <;> first | (subst c; exact u.symm) | skip
  split <;> first | (subst c; exact v.symm) | skip
  split
  · subst c; exact w.symm
  rfl

theorem recordsValid (h : witness k extend x) (u : Word) (n : Nat) :
    consistent k ((u.map name).zip ((u.map k).take n)) := by
  induction u generalizing n with
  | nil => simp [consistent]
  | cons a rest ih =>
    cases n with
    | zero => simp [consistent]
    | succ n =>
      intro e m
      simp only [List.map_cons,List.take_succ_cons,List.zip_cons_cons,List.mem_cons] at m
      rcases m with rfl|m
      · exact renamed h a
      exact ih n _ m

theorem records (h : witness k extend x) (pr : Terms.position (z32.map k) w i) :
    consistent k (require i w) := by
  have eq := pr.2
  rw [← List.map_drop] at eq
  unfold require
  have res := recordsValid h (z32.drop i) w.length
  rwa [eq] at res

theorem reads {t : Pins} (h : consistent k t) (s : Char) :
    consult t s = k s ∨ (consult t s = ' ' ∧ ∀ e ∈ t, e.1 ≠ s) := by
  induction t with
  | nil => exact .inr ⟨rfl,by simp⟩
  | cons e rest ih =>
    obtain ⟨a,b⟩ := e
    by_cases same : s = a
    · subst s
      exact .inl (by simpa [consult] using (h (a,b) (by simp)).symm)
    simp only [consult,same,ite_false]
    rcases ih (fun e m => h e (.tail _ m)) with eq|⟨eq,absent⟩
    · exact .inl eq
    refine .inr ⟨eq,?_⟩
    intro e m
    rcases List.mem_cons.mp m with rfl|mem
    · exact Ne.symm same
    exact absent e mem

theorem contains {t : Pins} (w : witness k extend x) (h : consistent k t) :
    includes (partialKey t) k := by
  intro s
  unfold partialKey
  rcases reads h (name s) with yes|no
  · exact .inr (yes.trans (renamed w s))
  exact .inl no.1

theorem agrees {t : Pins} (h : consistent k t) : consistent (consult t) t := by
  intro e m
  rcases reads h e.1 with yes|no
  · exact yes.trans (h _ m)
  exact (no.2 e m rfl).elim

theorem kept (h : includes l k) (w : Word) : (visible l w).Sublist (w.map k) := by
  induction w with
  | nil => simp [visible]
  | cons a rest ih =>
    change ((l a :: rest.map l).filter _).Sublist (k a :: rest.map k)
    rw [List.filter_cons]
    split
    · rename_i ne
      rw [Or.resolve_left (h a) (bne_iff_ne.mp ne)]
      exact ih.cons_cons _
    exact ih.cons _

end Zodiac.Alternatives
