import Zodiac.Copied.Retain
import Zodiac.Exempt.Rules

namespace Zodiac.Copied

open Rotation Runs Window Inverse
open Forward (Near clean fill edits)
open Whole (phrase masks guess)
open Exempt (value)

set_option maxRecDepth 32768
set_option maxHeartbeats 90000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {m u v w x y z : Word} {i j n : Nat} {a b c : Char}

theorem restrictPair (h : Overlap.joint z13 z k) (g : k a = k b) :
    Common (retain [a,b] z13) (retain [a,b] z) := by
  have erase (t : Word) : retain [a,b] (project k (k b) t) = retain [a,b] t := by
    unfold retain project
    rw [List.filter_filter]
    apply List.filter_congr
    intro c _
    by_cases mem : c ∈ [a,b]
    · have same : k c = k b := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl|rfl
        · exact g
        rfl
      simp [mem,same]
    simp [mem]
  rw [← erase z13,← erase z]
  exact filter_common _ (h _)

theorem impossible (q : i ∈ slots) (w : changed z i) (h : Overlap.joint z13 z k) :
    stopped (z32.map k) i ≠ true := by
  intro s
  simp only [stopped,collision,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,
    List.any_eq_true,beq_iff_eq] at s
  rcases s with ⟨p,f,c,v,r⟩|⟨⟨n,t⟩,c,v,r⟩
  · obtain ⟨g,e⟩ := blockX _ f
    obtain ⟨m,d,a⟩ := e _ v
    rw [Exempt.resolved rfl g,Exempt.resolved rfl m] at r
    have u : c ∈ z := remains q w m
    exact d (doubled (a:=p.1) (b:=c) (restrictPair h r) (.inl a)
      (.inr (by simp [retain,u]))).symm
  obtain ⟨m,d,a⟩ := blockY _ v
  rw [Exempt.resolved rfl (by decide +kernel),Exempt.resolved rfl m] at r
  have u : c ∈ z := remains q w m
  have a' : List.IsInfix ['O','O'] (retain ['O',c] z) :=
    a.trans (List.IsInfix.filter _ (retained q n t w))
  exact d (doubled (a:='O') (b:=c) (restrictPair h r) (.inr a')
    (.inr (by simp [retain,u]))).symm

end Zodiac.Copied
