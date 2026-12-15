import Zodiac.Counting.Total
import Zodiac.Misprint.Continuation

namespace Zodiac.Counting

open Misprint Completion Rotation

variable {stock : Bool} {p : Placement} {g : Key Char} {w : Word}

theorem phraseIff : Phrase ((printed p).map g) ↔ Supply g p addPhrase := by
  change [g (clean p 19),g (clean p 20),g (clean p 21),g (clean p 22),
    g (clean p 23),g (clean p 24)] = ['Y','O','U','A','N','D'] ↔ _
  have letters : addPhrase = [(19,'Y'),(20,'O'),(21,'U'),(22,'A'),(23,'N'),(24,'D')] := rfl
  simp [Supply,letters]

theorem forward (hp : possible p) (a : Match stock p addPhrase w) :
    p = (15,23) ∨ p = (16,23) := by
  obtain ⟨g,⟨u,s⟩,_⟩ := a
  obtain ⟨f,k,h,same⟩ := (characterization _ hp _).mpr u.1
  apply forwardOfYou (permitted hp) h
  exact ⟨(same _ (by decide : 19 ∈ long)).trans (s (19,'Y') (by decide)),
    (same _ (by decide : 20 ∈ long)).trans (s (20,'O') (by decide)),
    (same _ (by decide : 21 ∈ long)).trans (s (21,'U') (by decide))⟩

theorem dropPhrase (a : Match stock p addPhrase w) : Match stock p [] w ∧ Phrase w := by
  obtain ⟨g,⟨t,extra⟩,rfl⟩ := a
  exact ⟨⟨g,⟨t,by simp [Supply]⟩,rfl⟩,phraseIff.mpr extra⟩

theorem phraseParts (stock : Bool) (w : Word) :
    Match stock (15,23) addPhrase w ∨ Match stock (16,23) addPhrase w ↔
      AnyReading stock w ∧ Phrase w := by
  constructor
  · rintro (m|m)
    · exact ⟨⟨(15,23),by decide,(dropPhrase m).1⟩,(dropPhrase m).2⟩
    · exact ⟨⟨(16,23),by decide,(dropPhrase m).1⟩,(dropPhrase m).2⟩
  · rintro ⟨⟨p,hp,g,⟨t,_⟩,rfl⟩,phrase⟩
    have m : Match stock p addPhrase ((printed p).map g) :=
      ⟨g,⟨t,phraseIff.mp phrase⟩,rfl⟩
    rcases forward hp m with rfl|rfl
    · exact .inl m
    · exact .inr m

theorem withPhrase (stock : Bool) :
    Size (fun w => AnyReading stock w ∧ Phrase w) (subtotal stock phrases) := by
  have a := matchSize (p := (15,23)) (e := addPhrase) (by decide +kernel) stock
  have b := matchSize (p := (16,23)) (e := addPhrase) (by decide +kernel) stock
  have disjoint (w : Word) (x : Match stock (15,23) addPhrase w)
      (y : Match stock (16,23) addPhrase w) : False := by
    obtain ⟨eq,_⟩ := mustPair (by decide) (by decide) (by decide)
      (dropPhrase x).1 (dropPhrase y).1
    contradiction
  have totalCount := (a.union b disjoint).transport (phraseParts stock)
  simpa [subtotal,phrases] using totalCount

theorem addedPhrase : AddedPhrase := by
  have inside := (withPhrase true).transport (fun w => and_congr_left' (actual w))
  have full := (withPhrase false).transport (fun w => and_congr_left' (allCaps w))
  rw [phraseSum.1] at full
  rw [phraseSum.2] at inside
  exact ⟨inside,full⟩

end Zodiac.Counting
