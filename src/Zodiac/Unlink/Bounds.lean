import Zodiac.Unlink.Statements
import Zodiac.Attestation.Band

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

open Alternatives (consult consistent includes visible)
open Conjunction (fee residual fixedLetters menu)

def raw (f : Option Char) := (z32.drop (begins f)).zip (target f)

theorem read (k : Key Char) (w : Word) (n : Nat) :
    consistent k (w.zip ((w.map k).take n)) := by
  induction w generalizing n with
  | nil => simp [consistent]
  | cons s w ih =>
    cases n with
    | zero => simp [consistent]
    | succ n =>
      intro e h
      simp only [List.map_cons,List.take_succ_cons,List.zip_cons_cons,List.mem_cons] at h
      rcases h with rfl|h
      · rfl
      exact ih n _ h

theorem seen (h : pair pad v form k) : includes (consult (raw form)) k := by
  have eq := h.2.2.2.2.2.2
  rw [← List.map_drop] at eq
  have g := read k (z32.drop (begins form)) (target form).length
  rw [eq] at g
  intro s
  rcases Alternatives.reads g s with yes|no
  · exact .inr yes
  exact .inl no.1

theorem limits (pad : Bool) : ∀ f ∈ menu pad,
    visible (consult (raw f)) residual = fee f ∧ consult (raw f) 'A' = 'O' ∧
    consult (raw f) 'M' = (if f.isSome then 'R' else 'N') ∧
    (f.isSome = true → consult (raw f) '[' = 'W') := by
  cases pad <;> decide +kernel

theorem fixed (h : pair pad v form k) (m : form ∈ menu pad) : fixedLetters form k := by
  have p := seen h
  obtain ⟨_,a,g,w⟩ := limits pad _ m
  have one := p 'A'
  have two := p 'M'
  have three := p '['
  rw [a] at one
  rw [g] at two
  cases form with
  | none =>
    exact ⟨(one.resolve_left (by decide +kernel)).symm,(two.resolve_left (by decide +kernel)).symm⟩
  | some c =>
    change 'R' = ' ' ∨ 'R' = k 'M' at two
    rw [w rfl] at three
    exact ⟨(one.resolve_left (by decide +kernel)).symm,(two.resolve_left (by decide +kernel)).symm,
      (three.resolve_left (by decide +kernel)).symm⟩

theorem bound (h : pair pad v form k) (m : form ∈ menu pad) (a : Char) :
    (signs.map k).count a + ("CLPW".toList.map k).count a + (fee form).count a ≤ sharedSize pad a := by
  have ⟨_,s,_,f,g,_⟩ := h
  have all := ((fitsBoth s pad).mp ⟨f,g⟩).2.2 a
  have price := (Alternatives.kept (seen h) residual).count_le a
  rw [(limits pad _ m).1] at price
  rw [(Projection.arranged.map k).count_eq a] at all
  change ((signs ++ "CLPW".toList ++ Conjunction.residual).map k).count a ≤ sharedSize pad a at all
  rw [List.map_append,List.map_append,List.count_append,List.count_append] at all
  omega

theorem cleanKey (s : simple k) : (signs.map k).Nodup := by
  apply Counting.ndMap (by decide +kernel)
  exact fun c hc d hd => s c ((signsSeen c).mp hc) d ((signsSeen d).mp hd)

theorem covered (h : pair pad v form k) (m : form ∈ menu pad) : Attestation.covers form.isSome k := by
  refine Attestation.withLetters m ?_ (fixed h m)
  intro a ha
  have l := (Conjunction.spareTest pad _ m).1
  have cost := bound h m a
  have n := List.count_pos_iff.mpr ha
  apply l
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    have hs' := List.mem_append_left z32 ((signsSeen _).mp hs)
    exact (allowed pad _ (h.1 _ hs')).1.mpr
      ⟨available h.2.2.2.1 _ hs',available h.2.2.2.2.1 _ hs'⟩
  omega

theorem repeated (h : pair pad v form k) (m : form ∈ menu pad)
    (g : a ∈ "CLPW".toList) (f : b ∈ signs) (e : k a = k b) : 2 ≤ sharedSize pad (k b) := by
  have cost := bound h m (k b)
  have t := List.count_pos_iff.mpr (List.mem_map.mpr ⟨a,g,e⟩ : k b ∈ "CLPW".toList.map k)
  have u := List.count_pos_iff.mpr (List.mem_map.mpr ⟨b,f,rfl⟩ : k b ∈ signs.map k)
  omega

theorem noPW (h : pair pad v none k) (u : k '0' = 'U') (f : k 'K' ∈ ['F','G']) : free v := by
  have n : none ∈ menu pad := .head _
  have size : ∀ a ∈ ['U','F','G'], sharedSize pad a = 1 := by cases pad <;> decide +kernel
  constructor
  · intro p
    have b := repeated h n (by decide +kernel) (by decide +kernel) (h.2.2.1.2.2.1 p)
    rw [u,size 'U' (by decide +kernel)] at b
    omega
  intro w
  have b := repeated h n (by decide +kernel) (by decide +kernel) (h.2.2.1.2.2.2 w)
  rw [size _ (.tail _ f)] at b
  omega

end Zodiac.Unlink
