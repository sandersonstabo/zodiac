import Zodiac.Attestation.Statements

namespace Zodiac.Attestation

open Rotation Runs Window Inverse
open Conjunction (short matchesKey)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws : List Word}

theorem lengthLexicon : lexicon.length = 599 := by decide +kernel

theorem nonemptyWords : ∀ w ∈ lexicon, 1 ≤ w.length := by decide +kernel

def extra (k : Key Char) (b c : Char) := if c = ' ' then b else k c

theorem same (h : clean p) (k : Key Char) (b : Char) : p.map k = p.map (extra k b) := by
  apply List.map_congr_left
  intro c m
  exact (ite_eq_right (show c ≠ ' ' from fun e => h (e ▸ m))).symm

def generated (k : Key Char) (p w : Word) := ∃ q ∈ edits p, ∃ b, w = q.map (extra k b)

theorem lift (h : Near x w) (h₁ : x = p.map k) (cl : clean p) : generated k p w := by
  induction h generalizing p with
  | done =>
    have g : p = [] := List.map_eq_nil_iff.mp h₁.symm
    subst p
    exact ⟨[],by decide +kernel,'A',rfl⟩
  | keep c _ ih =>
    obtain ⟨d,t,rfl,e,f⟩ := List.map_eq_cons_iff.mp h₁.symm
    simp only [clean,List.mem_cons,not_or] at cl
    obtain ⟨q,m,b,rfl⟩ := ih f.symm cl.2
    refine ⟨d::q,?_,b,?_⟩
    · rw [edits]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)
    simp [extra,Ne.symm cl.1,e]
  | replace _ b _ =>
    obtain ⟨d,t,rfl,e,f⟩ := List.map_eq_cons_iff.mp h₁.symm
    simp only [clean,List.mem_cons,not_or] at cl
    refine ⟨' '::t,by simp [edits],b,?_⟩
    rw [← f,same cl.2 k b]
    rfl
  | «omit» =>
    obtain ⟨d,t,rfl,e,f⟩ := List.map_eq_cons_iff.mp h₁.symm
    simp only [clean,List.mem_cons,not_or] at cl
    exact ⟨t,by simp [edits],'A',f.symm.trans (same cl.2 k _)⟩
  | add b _ =>
    refine ⟨' '::p,?_,b,?_⟩
    · cases p <;> simp [edits]
    rw [h₁,same cl k b]
    rfl
  | reverse _ _ _ =>
    obtain ⟨d,t,rfl,e,f⟩ := List.map_eq_cons_iff.mp h₁.symm
    obtain ⟨r,s,rfl,g,l⟩ := List.map_eq_cons_iff.mp f
    refine ⟨r::d::s,by simp [edits,Forward.flip],'A',?_⟩
    have sub : clean (r::d::s) := by
      simp only [clean,List.mem_cons,not_or] at *
      exact ⟨cl.2.1,cl.1,cl.2.2⟩
    rw [← same sub]
    simp only [List.map_cons,e,g,l]

end Zodiac.Attestation
