import Zodiac.Sections.End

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

theorem noL (f : Frame pad v x k) (c : k 'C' = 'O') (l : relaxed (beginning (z32.map k)))
    (n : (beginning (z32.map k)).count 'O' = 3) : k '9' ≠ 'L' := by
  intro b
  have m : Outside.Fills (Outside.start 'L' (k '[')) (beginning (z32.map k)) := by
    change Outside.Fills (Outside.start 'L' (k '[')) [k 'C',k '9',k 'J',k '|',k '#',k 'O',k 'k',k '[']
    exact .cons (.inr c.symm) (.cons (.inr b.symm) (.cons (.inl rfl) (.cons (.inl rfl) (.cons (.inl rfl)
      (.cons (.inr (center f).symm) (.cons (.inl rfl) (.cons (.inr rfl) .nil)))))))
  have e := Outside.relaxedParse m n l
  rw [Outside.failed (fs f)] at e
  contradiction

theorem endU (f : Frame pad v x k) (c : k 'C' = 'O') (l : relaxed (beginning (z32.map k)))
    (n : (beginning (z32.map k)).count 'O' = 3) (a : k 'E' = 'U') (b : k 'z' = 'W')
    (r : exact (ending (z32.map k))) :
    pad = true ∧ 'W' ∉ v ∧ ending (z32.map k) = "OUTWEEK".toList := by
  obtain ⟨ws,m,e⟩ := words (endFill f (List.mem_singleton.mpr c) (loops f).2 a b) r
  have g := finishU _ m
  rw [e] at g
  have w := (g (noSpare f c)).resolve_left (noL f c l n)
  have j : k 'W' = 'E' := congrArg (fun t => atPos t 5) w
  have i : k '9' = 'K' := congrArg (fun t => atPos t 6) w
  have active := observedK f (List.mem_map.mpr ⟨'9',by decide +kernel,i⟩)
  refine ⟨active,?_,w⟩
  intro u
  have p := f.key.2.2.1.2.2.2 u
  have q : k 'K' = atPos x 5 := congrArg (fun t => atPos t 5) f.text
  have test : ∀ x ∈ shortSet, atPos x 5 ≠ 'E' := by decide +kernel
  exact test _ f.short (q.symm.trans (p.symm.trans j))

theorem nine (f : Frame pad v x k) (c : k 'C' = 'O') (l : relaxed (beginning (z32.map k)))
    (n : (beginning (z32.map k)).count 'O' = 3) (s : k '[' = 'S') :
    k '9' ∈ "OK".toList := by
  by_cases h : k '9' ∈ "OK".toList
  · exact h
  have d : k '9' ∈ loop.filter (· ∉ ['O','K']) := List.mem_filter.mpr ⟨(loops f).2,decide_eq_true h⟩
  exact (forbidden (openFill f (List.mem_singleton.mpr c) d (List.mem_singleton.mpr s)) n l).elim

theorem endV (f : Frame pad v x k) (c : k 'C' = 'O') (l : relaxed (beginning (z32.map k)))
    (n : (beginning (z32.map k)).count 'O' = 3) (a : k 'E' = 'V') (b : k 'z' = 'R')
    (s : k '[' = 'S') (r : exact (ending (z32.map k))) :
    ending (z32.map k) ∈ otherEnds ∧
    (beginning (z32.map k) = alternate ∨ beginning (z32.map k) ∈ alternates) ∧
    ¬ strict (ending (z32.map k)) false := by
  have slots := endFill f (List.mem_singleton.mpr c) (nine f c l n s) a b
  have all : ∀ t ∈ parse (right ['O'] "OK".toList 'V' 'R'), t.flatten = ending (z32.map k) →
      ending (z32.map k) ∈ otherEnds ∧ k '9' = 'O' ∧ 1 < (t.filter Attestation.little).length := by
    intro t m e
    have g := finishV _ m
    rw [e] at g
    exact g (noSpare f c)
  obtain ⟨t,m,e⟩ := words slots r
  obtain ⟨ok,o,_⟩ := all t m e
  refine ⟨ok,twoO (openFill f (List.mem_singleton.mpr c) (List.mem_singleton.mpr o)
    (List.mem_singleton.mpr s)) n l,?_⟩
  rintro ⟨vs,⟨sup,max⟩,eq⟩
  change ending (z32.map k) = vs.flatten at eq
  rw [eq] at slots
  exact (Nat.not_lt.mpr max) (all _ (collect slots sup) eq.symm).2.2

end Zodiac.Sections
