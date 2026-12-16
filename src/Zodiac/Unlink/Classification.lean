import Zodiac.Unlink.Examples

namespace Zodiac.Unlink

open Rotation Runs Window Inverse
open Conjunction (begins target)
open Attestation (utterance lexicon first second)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws vs ls rs : List Word}

def restore (w : Word) := w.take 4 ++ atPos w 5 :: w.drop 4

theorem undo (k : Key Char) (b : Char) : restore (Attestation.skip.map (Attestation.extra k b)) = z13.map k := rfl

theorem added : ∀ w ∈ Attestation.extraPair, (w, restore w.flatten) ∈ more := by decide +kernel

theorem classification : Classification := by
  intro pad v form m ws x
  constructor
  · rintro ⟨⟨k,h,rfl⟩,⟨sup,num⟩,near⟩
    obtain ⟨p,mem,b,e⟩ := Attestation.lift near rfl (by unfold clean; decide +kernel)
    have g : ws ∈ Attestation.parse form.isSome p :=
      Attestation.complete (cleanKey h.2.1) (covered h m) (Attestation.safeMasks p mem) (by omega) num sup e
    obtain ⟨rfl,⟨rfl,t⟩|⟨rfl,t⟩⟩ := Attestation.choices mem g
    · have a := Attestation.inside ws t
      rw [e,Attestation.replace] at a
      exact ⟨rfl,.inl a⟩
    have a := added ws t
    rw [e,undo] at a
    have fixed := Attestation.missing t e
    exact ⟨rfl,.inr ⟨noPW h fixed.1 fixed.2,a⟩⟩
  rintro ⟨rfl,h|⟨f,t⟩⟩
  · exact oldCases _ _ h
  exact newCases _ f t

theorem only : Only := by
  intro pad v form m x
  constructor
  · rintro ⟨ws,h⟩
    obtain ⟨rfl,t|⟨f,t⟩⟩ := (classification _ _ _ m _ _).mp h
    · simp only [Attestation.answers,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at t
      exact ⟨rfl,by grind⟩
    simp only [more,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at t
    exact ⟨rfl,by grind⟩
  rintro ⟨rfl,rfl|rfl|⟨f,rfl|rfl⟩⟩
  · exact ⟨Attestation.text "LEFT".toList,oldCases _ _ (by decide +kernel)⟩
  · exact ⟨Attestation.text "REST".toList,oldCases _ _ (by decide +kernel)⟩
  · exact ⟨words 'F',newCases _ f (by decide +kernel)⟩
  exact ⟨words 'G',newCases _ f (by decide +kernel)⟩

theorem error : Error := by
  intro pad v form m ws x h
  obtain ⟨rfl,t|⟨f,t⟩⟩ := (classification _ _ _ m _ _).mp h
  · obtain ⟨ne,c,mc,ec,n⟩ := Attestation.change pad true none m ws x (Attestation.realize pad true t)
    exact ⟨ne,.inl ⟨n,c,mc,ec⟩⟩
  have g : ∀ z ∈ more, z.2 ≠ z.1.flatten ∧ atPos z.2 4 = 'U' ∧ z.2.eraseIdx 4 = z.1.flatten := by
    decide +kernel
  exact ⟨(g (ws,x) t).1,.inr ⟨f,(g (ws,x) t).2⟩⟩

end Zodiac.Unlink
