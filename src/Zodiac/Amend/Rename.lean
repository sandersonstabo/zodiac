import Zodiac.Amend.Angle

namespace Zodiac.Amend

open Rotation Runs Counting Window Inverse Terms Projection
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 58000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

def trade (b c : Char) : Char :=
  if c = b then 'C' else if c = 'C' then b else c

theorem twice (b c : Char) : trade b (trade b c) = c := by
  by_cases same : c = b
  · subst c
    by_cases eq : b = 'C' <;> simp [trade,eq]
  by_cases eq : c = 'C' <;> simp [trade,same,eq]

theorem twiceWord (b : Char) (u : Word) : (u.map (trade b)).map (trade b) = u := by
  rw [List.map_map]
  have eq : trade b ∘ trade b = id := funext (twice b)
  simp [eq]

theorem exchanged (b c d : Char) : trade b c = d ↔ c = trade b d := by
  constructor
  · rintro rfl
    exact (twice _ _).symm
  rintro rfl
  exact twice _ _

theorem keeps (f : fits k p) (same : p b = p 'C') : fits (trade b ∘ k) p := by
  intro c
  have value : p (trade b c) = p c := by
    unfold trade
    split
    · next e => rw [e,same]
    split
    · next e => rw [e,same]
    rfl
  obtain ⟨w,nd,len,hx,hy⟩ := f (trade b c)
  have letter (v : Word) : project (trade b ∘ k) c v = project k (trade b c) v := by
    simp only [project,Function.comp_apply,exchanged]
  rw [letter,letter]
  exact ⟨w,nd,len.trans value,hx,hy⟩

theorem renamed (s : simultaneous pad extend x y) (m : b ∈ lone pad) :
    simultaneous pad extend (x.map (trade b)) (y.map (trade b)) := by
  obtain ⟨k,w,rfl,f,g⟩ := s
  have data : ∀ c ∈ lone pad, c ∈ Partial.alphabet ∧ small pad c = small pad 'C' ∧
      large pad c = large pad 'C' := by cases pad <;> decide +kernel
  obtain ⟨alphabetic,eq1,eq2⟩ := data _ m
  refine ⟨trade b ∘ k,⟨?_,?_,?_,?_⟩,(List.map_map).symm,keeps f eq1,keeps g eq2⟩
  · intro c hc
    change trade b (k c) ∈ Partial.alphabet
    unfold trade
    split
    · decide +kernel
    split
    · exact alphabetic
    exact w.1 _ hc
  · intro a ha c hc same
    have h := (exchanged ..).mp same
    rw [Function.comp_apply,twice] at h
    exact w.2.1 a ha c hc h
  · obtain ⟨ac,nl,zp,kw⟩ := Inverse.starts w
    exact makesRun ⟨congrArg (trade b) ac,congrArg (trade b) nl,
      congrArg (trade b) zp,fun e => congrArg (trade b) (kw e)⟩
  rw [← w.2.2.2,List.map_map]

theorem carry (p : position y v t) (f : Key Char) : position (y.map f) (v.map f) t := by
  unfold Terms.position
  rw [List.length_map,← List.map_drop,← List.map_take,p.2]
  exact ⟨p.1,rfl⟩

theorem canTrade (s : base pad extend k) (nd : openD extend k)
    (h : 'H' ∉ signs.map k) (m : room pad k) :
    replaceAt pad extend false 2 (z13.map k) := by
  obtain ⟨b,member,ne,fresh⟩ := m
  have table : ∀ c ∈ lone pad, c ∈ Partial.alphabet ∧ c ≠ 'H' ∧ c ≠ 'D' ∧
      angle.map (trade c) = angle ∧ distance.map (trade c) = distance.set 2 c :=
    by cases pad <;> decide +kernel
  obtain ⟨alphabetic,bh,bd,left,right⟩ := table _ member
  have prior : ∃ y, simultaneous pad extend (z13.map k) y := by
    obtain ⟨l,w,f,g,_⟩ := buildPairs (o := b) (n := k 'A') s.1
      ⟨by change [k 'A'] ⊆ long;simpa using s.2,
       .inl ⟨member,fresh⟩,.inl (.head _),
       fun eq => fresh (List.mem_map.mpr ⟨'A',by decide +kernel,eq.symm⟩)⟩
    exact ⟨_,l,w,rfl,f,g⟩
  obtain ⟨y,prior⟩ := prior
  have alt := renamed prior member
  rw [List.map_map] at alt
  have fit : admits pad extend true (z13.map (trade b ∘ k)) := by
    apply exactIff.mpr
    refine ⟨active alt,⟨?_,?_⟩,?_⟩
    · rw [← List.map_map]
      rintro mem
      obtain ⟨c,hc,eq⟩ := List.mem_map.mp mem
      have same := (exchanged ..).mp eq
      rw [show trade b 'C' = b by simp [trade,Ne.symm ne]] at same
      exact fresh (same ▸ hc)
    · rw [← List.map_map]
      intro mem
      obtain ⟨c,hc,eq⟩ := List.mem_map.mp mem
      have same := (exchanged ..).mp eq
      rw [show trade b 'H' = 'H' by simp [trade,Ne.symm bh]] at same
      exact h (same ▸ hc)
    unfold openD
    rw [← List.map_map,← List.map_take]
    intro mem
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp mem
    have same := (exchanged ..).mp eq
    rw [show trade b 'D' = 'D' by simp [trade,Ne.symm bd]] at same
    exact nd (same ▸ hc)
  obtain ⟨z,t,read,second,other⟩ := fit
  obtain ⟨r,first,apart⟩ := other rfl
  have result := renamed read member
  rw [← List.map_map,twiceWord] at result
  have one := carry first (trade b)
  have two := carry second (trade b)
  rw [left] at one
  rw [right] at two
  exact ⟨by decide +kernel,b,alphabetic,ne,_,r,t,result,one,two,
    by change Terms.apart angle (distance.set 2 b) r t; unfold Terms.apart; rw [List.length_set]; exact apart⟩

end Zodiac.Amend
