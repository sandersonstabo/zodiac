import Zodiac.Copied.Statements
import Zodiac.Outside.Mask
import Zodiac.Whole.Classification

namespace Zodiac.Copied

open Rotation Runs Window Inverse
open Forward (Near clean fill edits)
open Whole (phrase masks guess)
open Exempt (value)

set_option maxRecDepth 32768
set_option maxHeartbeats 90000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {m u v w x y z : Word} {i j n : Nat} {a b c : Char}

theorem readNear (h : Near x y) (k : Key Char) : Near (x.map k) (y.map k) := by
  induction h with
  | done => exact .done
  | keep c _ ih => exact .keep (k c) ih
  | replace a b t => exact .replace (k a) (k b) (t.map k)
  | «omit» c t => exact .omit (k c) (t.map k)
  | add c t => exact .add (k c) (t.map k)
  | reverse a b t => exact .reverse (k a) (k b) (t.map k)

theorem push (h : Location v w m) (a : Char) (p : c ≠ ' ') : Location (a::v) (a::w) (c::m) := by
  intro f
  have g : ' ' ∈ m := (List.mem_cons.mp f).resolve_left p.symm
  rw [List.idxOf_cons,beq_eq_false_iff_ne.mpr p]
  rcases h g with ⟨l,u⟩|⟨l,b,u⟩
  · exact .inl ⟨by simp [l],by simp [u]⟩
  exact .inr ⟨by simp [l],b,by simp [u]⟩

theorem encode (h : Near w v) (n : clean (w.map k)) :
    ∃ m ∈ edits (w.map k), Location v w m ∧ ∃ a, v.map k = fill m a := by
  induction h with
  | done =>
    exact ⟨[],by simp [edits],by simp [Location],'A',rfl⟩
  | keep c g ih =>
    simp only [clean,List.map_cons,List.mem_cons,not_or] at n
    obtain ⟨m,t,f,b,d⟩ := ih n.2
    refine ⟨k c::m,?_,push f c (Ne.symm n.1),b,?_⟩
    · rw [List.map_cons,edits]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,t,rfl⟩)
    rw [List.map_cons,fill,List.map_cons,Forward.change,ite_eq_right (Ne.symm n.1),← fill,d]
  | replace a b t =>
    refine ⟨' '::t.map k,by simp [edits],?_,k b,?_⟩
    · exact fun _ => .inr ⟨by simp,a,by simp⟩
    change k b::t.map k = k b::fill (t.map k) (k b)
    rw [Forward.literal (fun g => n (by simp [g]))]
  | «omit» a t =>
    have u : clean (t.map k) := fun g => n (by simp [g])
    exact ⟨t.map k,by simp [edits],fun f => False.elim (u f),'A',(Forward.literal u _).symm⟩
  | add a t =>
    refine ⟨' '::t.map k,?_,fun _ => .inl ⟨by simp,by simp⟩,k a,?_⟩
    · cases t <;> simp [edits]
    change k a::t.map k = k a::fill (t.map k) (k a)
    rw [Forward.literal n]
  | reverse a b t =>
    have u : clean (k b::k a::t.map k) := by
      simp only [clean,List.map_cons,List.mem_cons,not_or] at *
      exact ⟨n.2.1,n.1,n.2.2⟩
    exact ⟨k b::k a::t.map k,by simp [edits,Forward.flip],fun f => False.elim (u f),'A',
      (Forward.literal u _).symm⟩

end Zodiac.Copied
