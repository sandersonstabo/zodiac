import Zodiac.Sections.Construction

namespace Zodiac.Sections

open Rotation Runs Window Inverse
open Conjunction (begins target)
open Attestation (utterance lexicon second)
open Outside (beginning ending exact relaxed)
open Unlink (pair joint third fourth links free)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws vs ls rs : List Word}

theorem lower (m : (x,y) ∈ observed) (g : includeLinks v x y) : survivor false v x y := by
  obtain ⟨t,a,b⟩ := witnesses m
  have l := (asText t.2.2.1 t.2.2.2.1).mpr g
  obtain ⟨h,r,s⟩ := Unlink.fromTest t l
  have any : ∃ ws, Unlink.reading false v none ws x :=
    (Unlink.only false v none (.head _) _).mpr ⟨rfl,.inr (.inr ⟨((criterion m).mp g).1,a⟩)⟩
  obtain ⟨ws,read⟩ := any
  refine ⟨⟨none,ws,.head _,read,_,h,r,s⟩,?_⟩
  rcases b with ⟨e,d⟩|⟨e,d⟩
  · exact .inr ⟨openLeft e,by rw [d]; exact closedLeft⟩
  exact .inl ⟨openRight e,closedRight d⟩

theorem condition : Condition := by
  intro v x y
  constructor
  · intro h
    have m := upper h
    obtain ⟨⟨_,_,g⟩,_⟩ := h
    obtain ⟨k,p,r,s⟩ := g.2.2
    exact ⟨m,(criterion m).mp ((asText r s).mp p.2.2.1)⟩
  rintro ⟨m,g⟩
  exact lower m ((criterion m).mpr g)

theorem eighteen : Eighteen := by
  intro x y
  rw [condition]
  simp [Unlink.free]

instance (v x y : Word) : Decidable (includeLinks v x y) := by
  unfold includeLinks
  infer_instance

def compatible (v : Word) := observed.filter fun t =>
  decide (includeLinks v t.1 t.2)

def Count : Prop :=
  ∀ v, (compatible v).Nodup ∧
    (∀ x y, (x,y) ∈ compatible v ↔ survivor false v x y) ∧
    (compatible v).length = if 'P' ∈ v ∨ 'W' ∈ v then 0 else if 'C' ∈ v ∨ 'L' ∈ v then 15 else 18

theorem count : Count := by
  intro v
  have equiv : ∀ x y, (x,y) ∈ compatible v ↔ survivor false v x y := by
    intro x y
    rw [compatible,List.mem_filter,decide_eq_true_eq,condition]
    exact and_congr_right fun m => criterion m
  refine ⟨size.1.filter _,equiv,?_⟩
  split
  · rename_i h
    have e : compatible v = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      rintro ⟨x,y⟩ m
      have r := ((condition v x y).mp ((equiv x y).mp m)).2.1
      exact h.elim r.1 r.2
    rw [e]
    rfl
  rename_i h
  split
  · rename_i g
    have e : compatible v = observed.filter (fun t => decide (beginning t.2 ∈ alternates)) := by
      apply List.filter_congr
      rintro ⟨x,y⟩ m
      change decide (includeLinks v x y) = decide (beginning y ∈ alternates)
      have f : free v := ⟨fun p => h (.inl p),fun w => h (.inr w)⟩
      simp [criterion m,f,g]
    rw [e]
    decide +kernel
  rename_i g
  have e : compatible v = observed := by
    apply List.filter_eq_self.mpr
    rintro ⟨x,y⟩ m
    exact decide_eq_true ((criterion m).mpr ⟨⟨fun p => h (.inl p),fun w => h (.inr w)⟩,fun l => (g l).elim⟩)
  rw [e]
  exact size.2

end Zodiac.Sections
