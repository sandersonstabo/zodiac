import Zodiac.Retention.Absence
import Zodiac.Window.Necessary

namespace Zodiac.Retention

open Rotation Runs Window Overlap

set_option maxRecDepth 32768
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {α : Type} [DecidableEq α] {f : Key α} {k : Key Char} {p : SizeProfile}
variable {x y z t w : Word} {a b c : Char} {i j n : Nat} {pad extend : Bool}

theorem fullCycle (w : Word) : Fragment w w :=
  ⟨1,[],[],by simp [copies,List.replicate_succ]⟩

theorem within {v : Word} (h : v.IsInfix x) (u : Fragment w x) : Fragment w v := by
  obtain ⟨n,g⟩ := u
  exact ⟨n,h.trans g⟩

theorem copiesOne (n : Nat) (c : Char) : copies [c] n = List.replicate n c := by
  induction n with
  | zero => rfl
  | succ i ih =>
    unfold copies at *
    simp [List.replicate_succ,ih]

theorem lengthOne (nd : w.Nodup) (h : Fragment w x)
    (e : List.IsInfix [c,c] x) : w.length = 1 := by
  have m : c ∈ w := mem_fragment h (e.subset (by simp))
  have alone : w ⊆ [c] := by
    intro b mb
    exact List.mem_singleton.mpr (doubled ⟨w,nd,h,fullCycle w⟩ (.inl e) (.inr mb))
  exact Nat.le_antisymm (nd.length_le_of_subset alone) (List.length_pos_of_mem m)

theorem oneSign (s : simple f) (hx : x ⊆ z13) (hc : c ∈ z13) :
    ∀ d ∈ project f (f c) x, d = c := by
  intro d md
  obtain ⟨m,q⟩ := List.mem_filter.mp md
  exact s _ (hx m) _ hc (of_decide_eq_true q)

theorem projected (s : simple f) (hx : x ⊆ z13) (hc : c ∈ z13) :
    project f (f c) x = List.replicate (x.count c) c := by
  have all := oneSign s hx hc
  refine List.eq_replicate_iff.mpr ⟨?_,all⟩
  have size := List.count_eq_length.mpr (fun d m => (all d m).symm)
  rw [←size]
  exact List.count_filter (by simp)

theorem canRead (s : simple f) (hx : x ⊆ z13) {d : α}
    (seen : ∀ b ∈ x, f b = d → b ∈ w)
    (one : ∀ b ∈ x, f b = d → 1 < x.count b → w.length = 1) :
    Fragment w (project f d x) := by
  cases hv : project f d x with
  | nil => exact ⟨0,[],[],by simp [copies]⟩
  | cons c v =>
    have m : c ∈ project f d x := hv ▸ List.mem_cons_self
    have r := List.mem_filter.mp m
    have eq := of_decide_eq_true r.2
    obtain ⟨l,u,e⟩ := List.mem_iff_append.mp (seen _ r.1 eq)
    cases v with
    | nil => exact within ⟨l,u,by simp [e]⟩ (fullCycle w)
    | cons b t =>
      have rep := projected s hx (hx r.1)
      rw [eq,hv] at rep
      have g := congrArg List.length rep
      simp only [List.length_cons,List.length_replicate] at g
      have len := one c r.1 eq (by omega)
      rw [e,List.length_append,List.length_cons] at len
      have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
      have hu : u = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hl,hu] at e
      refine ⟨x.count c,[],[],?_⟩
      simp only [e,List.nil_append,List.append_nil,copiesOne]
      exact rep

theorem period : Period := by
  intro g q s full u hx
  constructor
  · intro ok c m g1
    obtain ⟨v,nd,len,l,_⟩ := ok (g c)
    have count : 1 < (project g (g c) u).count c := by
      unfold project
      rwa [List.count_filter (by simp)]
    exact len.symm.trans (lengthOne nd l (twice count (oneSign s hx (hx m))))
  intro bound b
  obtain ⟨v,nd,len,l,r⟩ := full b
  exact ⟨v,nd,len,canRead s hx
    (fun _ m eq => seenOnWheel l r (List.mem_append_left _ (hx m)) eq)
    (fun c m eq gt => len.trans (eq ▸ bound c m gt)),r⟩

end Zodiac.Retention
