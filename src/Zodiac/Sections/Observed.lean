import Zodiac.Sections.Closing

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

theorem excludeThird (g : x = Attestation.first ∨ x = second) : x ≠ third ∧ x ≠ fourth := by
  rcases g with rfl|rfl <;> decide +kernel

theorem returned : Returned := by
  rintro pad v x y ⟨⟨form,ws,h⟩,s⟩ g
  obtain ⟨k,f,rfl⟩ := frame h
  have p := excludeThird g
  rcases s with ⟨l,r⟩|⟨l,r⟩
  · obtain ⟨_,c,n⟩ := Unlink.forced _ _ _ _ _ _ h r
    rcases types f with ⟨_,a,b⟩|⟨xv,_⟩
    · obtain ⟨a,b,e⟩ := endU f c l n a b r
      exact ⟨a,b,e,by rw [e]; rcases g with rfl|rfl <;> rfl⟩
    exact (xv.elim p.1 p.2).elim
  exact (p.1 (precise f l r).1).elim

theorem noExtraK (f : Frame false v x k) (e : beginning (z32.map k) = w) (m : 'K' ∈ w) : False := by
  rw [← e] at m
  exact Bool.false_ne_true (observedK f (List.take_subset _ _ m))

theorem go (f : Frame false v x k) (l : exact (beginning (z32.map k)))
    (r : relaxed (ending (z32.map k))) :
    x = third ∧ beginning (z32.map k) ∈ lefts ∧ ending (z32.map k) = "GVORTOO".toList := by
  obtain ⟨u,c,g,a,b⟩ := precise f l r
  have m := a.resolve_left fun eq => noExtraK f eq (by decide +kernel)
  have n : ∀ w ∈ lefts, w.count 'O' = 1 := by decide +kernel
  have bound := enough f c g
  rw [n _ m] at bound
  exact ⟨u,m,(limitV b r).2 (by omega)⟩

theorem noOpening (f : Frame false v x k) (l : strict (beginning (z32.map k)) false) :
    False := by
  obtain ⟨ws,⟨sup,num⟩,e⟩ := l
  change beginning (z32.map k) = ws.flatten at e
  have t := loops f
  have p : Matches exactLeft (beginning (z32.map k)) := openFill f t.1 t.2 (fs f)
  have z := balance f
  rw [e] at p z
  have check : ∀ t ∈ parse exactLeft, prefixTest false t.flatten →
      (t.filter Attestation.little).length ≤ 1 → 'K' ∈ t.flatten := by
    unfold prefixTest
    decide +kernel
  exact noExtraK f e (check _ (collect p sup) z num)

theorem onlyV (h : joint false v form ws x (z32.map k)) (f : Frame false v x k)
    (l : relaxed (beginning (z32.map k))) (r : exact (ending (z32.map k))) :
    (x = third ∨ x = fourth) ∧ ending (z32.map k) ∈ otherEnds ∧
    beginning (z32.map k) ∈ alternates ∧ ¬ strict (ending (z32.map k)) false := by
  obtain ⟨_,c,n⟩ := Unlink.forced _ _ _ _ _ _ h r
  rcases types f with ⟨_,a,b⟩|⟨m,a,b,s⟩
  · exact (Bool.false_ne_true (endU f c l n a b r).1).elim
  obtain ⟨e,p,g⟩ := endV f c l n a b s r
  exact ⟨m,e,p.resolve_left fun eq => noExtraK f eq (by decide +kernel),g⟩

theorem tokens : Tokens := by
  rintro v x y ⟨⟨form,ws,h⟩,s⟩
  obtain ⟨k,f,rfl⟩ := frame h
  rcases s with ⟨⟨ls,lsSub,lsNear⟩,r⟩|⟨l,_⟩
  · have l : relaxed (beginning (z32.map k)) := ⟨ls,lsSub.1,lsNear⟩
    have q : exact (ending (z32.map k)) := by
      obtain ⟨rs,sup,e⟩ := r
      change ending (z32.map k) = rs.flatten at e
      exact ⟨rs,sup.1,e.symm⟩
    exact (onlyV h f l q).2.2.2 r
  exact noOpening f l

end Zodiac.Sections
