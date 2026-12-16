import Zodiac.Sections.Observed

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

theorem together (f : Frame pad v x k) :
    z32.map k = beginning (z32.map k) ++ target none ++ ending (z32.map k) := by
  rw [← shown f]
  rfl

theorem lastG (f : Frame pad v fourth k) : ending (z32.map k) ≠ "OVERIGO".toList := by
  intro eq
  have g : k 'W' = 'G' := congrArg (fun t => atPos t 5) eq
  have n := budget f 'G'
  rw [charge f,show (extra fourth).count 'G' = 1 by decide +kernel,
    show sharedSize pad 'G' = 1 by cases pad <;> decide +kernel] at n
  have t := List.count_pos_iff.mpr (List.mem_map.mpr ⟨'W',by decide +kernel,g⟩ : 'G' ∈ spare.map k)
  omega

theorem cross (f : Frame pad v x k) (l : beginning (z32.map k) ∈ ls)
    (r : ending (z32.map k) ∈ rs) : (x,z32.map k) ∈ across x ls rs :=
  List.mem_flatMap.mpr ⟨_,l,List.mem_map.mpr ⟨_,r,Prod.ext rfl (together f).symm⟩⟩

theorem upper (h : survivor false v x y) : (x,y) ∈ observed := by
  obtain ⟨⟨form,ws,g⟩,s⟩ := h
  obtain ⟨k,f,rfl⟩ := frame g
  unfold observed
  rw [List.mem_append,List.mem_append]
  rcases s with ⟨l,r⟩|⟨l,r⟩
  · obtain ⟨q,e,m,_⟩ := onlyV g f l r
    rcases q with rfl|rfl
    · exact .inl (.inr (cross f m e))
    exact .inr (cross f m ((List.mem_cons.mp e).resolve_left (lastG f)))
  obtain ⟨rfl,m,e⟩ := go f l r
  exact .inl (.inl (cross f m (List.mem_singleton.mpr e)))

theorem size : Size := by
  unfold Size
  decide +kernel

def includeLinks (v x y : Word) :=
  ('C' ∈ v → atPos y 25 = atPos x 0) ∧ ('L' ∈ v → atPos y 27 = atPos x 2) ∧
  ('P' ∈ v → atPos y 29 = atPos x 4) ∧ ('W' ∈ v → atPos y 30 = atPos x 5)

def Condition : Prop :=
  ∀ v x y, survivor false v x y ↔ (x,y) ∈ observed ∧ free v ∧
    (('C' ∈ v ∨ 'L' ∈ v) → beginning y ∈ alternates)

theorem asText (h : z13.map k = x) (g : z32.map k = y) : links v k ↔ includeLinks v x y := by
  subst x y
  rfl

def coincidence (x y : Word) :=
  (atPos y 25 = atPos x 0 ↔ beginning y ∈ alternates) ∧
  (atPos y 27 = atPos x 2 ↔ beginning y ∈ alternates) ∧
  atPos y 29 ≠ atPos x 4 ∧ atPos y 30 ≠ atPos x 5

theorem criterion (m : (x,y) ∈ observed) :
    includeLinks v x y ↔ free v ∧ (('C' ∈ v ∨ 'L' ∈ v) → beginning y ∈ alternates) := by
  have g : ∀ t ∈ observed, coincidence t.1 t.2 := by unfold coincidence; decide +kernel
  have a : coincidence x y := g (x,y) m
  unfold coincidence at a
  unfold includeLinks Unlink.free
  grind

end Zodiac.Sections
