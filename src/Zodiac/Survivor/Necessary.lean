import Zodiac.Survivor.Statements

namespace Zodiac.Survivor

open Rotation Runs Window Overlap
open Inverse (atPos)
open Visible (Triple)

set_option maxRecDepth 32768
set_option maxHeartbeats 72000000
set_option synthInstance.maxSize 4096

variable {w u v t x y : Word} {a b c : Char} {k : Key Char} {i j n : Nat} {d : Bool} {q : Triple}

theorem decoded (q : Triple) : tape.map (fill q) = literal := rfl

theorem original (q : Triple) : z32.map (fill q) = printed := rfl

theorem known (g : tape.map k = literal) (s : c ∈ tape) (q : Triple) : k c = fill q c :=
  List.map_inj_left.mp (g.trans (decoded q).symm) _ s

theorem sites : ∀ c ∈ z13 ++ z32, c ∈ tape ∨ c = 'N' ∨ c = '0' ∨ c = 'K' := by decide +kernel

theorem determined (h : tape.map k = literal) : pins k (read k) := by
  intro c m
  rcases sites c m with r|rfl|rfl|rfl
  · exact known h r _
  all_goals rfl

theorem restrict (h : joint x y k) (e : ∀ s ∈ u, k s = a) :
    Common (retain u x) (retain u y) := by
  have erase (t : Word) : retain u (project k a t) = retain u t := by
    unfold retain project
    rw [List.filter_filter]
    apply List.filter_congr
    intro c _
    by_cases mem : c ∈ u
    · simp [mem,e _ mem]
    simp [mem]
  rw [← erase x,← erase y]
  exact filter_common _ (h a)

def clashes (x : Word) (a b : Char) :=
  a ≠ b ∧ (b ∈ x ∨ b ∈ tape) ∧
  (List.IsInfix [a,a] (retain [a,b] x) ∨ List.IsInfix [a,a] (retain [a,b] tape))

instance (x : Word) (a b : Char) : Decidable (clashes x a b) := by unfold clashes; infer_instance

theorem different (h : joint x tape k) (p : clashes x a b) : k a ≠ k b := by
  intro e
  have v : ∀ c ∈ [a,b], k c = k b := by simp [e]
  have seen : b ∈ retain [a,b] x ∨ b ∈ retain [a,b] tape := by
    simpa [retain] using p.2.1
  exact p.1 (doubled (restrict h v) p.2.2 seen).symm

def witness := fill ('B','J','K')
def range (s : Char) := if s = 'N' then adjacent else if s = '0' then unused else 'D'::options

theorem excluded : ∀ x ∈ readings, ∀ b ∈ "N0K".toList, ∀ a ∈ Partial.alphabet, a ∉ range b →
    ∃ c ∈ tape, witness c = a ∧ (clashes x b c ∨ clashes x c b) := by decide +kernel

theorem allowed (u : x ∈ readings) (h : joint x tape k) (g : tape.map k = literal)
    (p : alphabetic k) (m : b ∈ "N0K".toList) : k b ∈ range b := by
  have seen : b ∈ z13 := (by decide +kernel : "N0K".toList ⊆ z13) m
  apply Classical.byContradiction
  intro o
  obtain ⟨c,v,r,t⟩ := excluded x u b m _ (p b (List.mem_append_left _ seen)) o
  have eq : k b = k c := r.symm.trans (known g v ('B','J','K')).symm
  exact t.elim (fun e => different h e eq) (fun e => different h e eq.symm)

theorem sharedE (u : x ∈ readings) (h : joint x tape k) (g : tape.map k = literal) : k 'K' ≠ 'D' := by
  intro e
  have d : k 'E' = 'D' := known g (by decide +kernel) ('B','J','K')
  have l : k 'L' = 'D' := known g (by decide +kernel) ('B','J','K')
  have v : ∀ c ∈ ['E','L','K'], k c = 'D' := by simp [e,d,l]
  obtain ⟨f,r,s⟩ := common_walk (restrict h v)
  have t : retain ['E','L','K'] x = ['E','K'] := by
    exact (by decide +kernel : ∀ w ∈ readings, retain ['E','L','K'] w = ['E','K']) x u
  rw [t] at r
  change Walk f ['E','L'] at s
  exact (by decide : 'K' ≠ 'L') (r.1.symm.trans s.1)

theorem necessary (h : valid k) : domain (read k) ∧ pins k (read k) := by
  obtain ⟨p,g,x,m,s⟩ := h
  have o : k 'K' ∈ 'D'::options := allowed m s g p (by decide +kernel : 'K' ∈ "N0K".toList)
  have f := (List.mem_cons.mp o).resolve_left (sharedE m s g)
  have w : clashes x '0' 'N' ∧ clashes x '0' 'K' :=
    (by decide +kernel : ∀ w ∈ readings, clashes w '0' 'N' ∧ clashes w '0' 'K') x m
  refine ⟨⟨?_,?_,f,Ne.symm (different s w.1),different s w.2⟩,determined g⟩
  · exact allowed m s g p (by decide +kernel : 'N' ∈ "N0K".toList)
  exact allowed m s g p (by decide +kernel : '0' ∈ "N0K".toList)

end Zodiac.Survivor
