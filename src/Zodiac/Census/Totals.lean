import Zodiac.Census.Singletons
import Zodiac.Census.Together

namespace Zodiac.Census

open Rotation Runs Counting Window Inverse Terms Projection Amend Omission
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

def firstSet (p e : Bool) (k : Key Char) := nearby p e (z13.map k)
def rest (p e : Bool) (k : Key Char) := additional p e (z13.map k)

theorem splitNearby : firstSet pad extend k ↔
    (plain pad extend k ∨ onlyH pad extend k) ∨ (permittedC pad extend k ∨ doublePass pad extend k) := by
  have alt := fullRule pad extend k
  have byH (h : 'C' ∉ signs.map k) : changedH pad extend k := .inl h
  simp only [firstSet,plain,onlyH,permittedC,onlyC,doublePass,dual,both,core]
  unfold changedD at *
  grind

theorem countedFirst : Measured firstSet ⟨186563474,71553412,768936460,230999834⟩ := by
  have one := countPlain.add countOnlyH (fun _ _ _ x y => x.2.2 y.2.1)
  have two := countPermitted.add countPass (fun _ _ _ x y => x.1.2.2 y.1.2.2)
  have all := one.add two (by
    intro p e k a b
    have c : 'C' ∉ signs.map k := a.elim (fun h => h.2.1) (fun h => h.2.2)
    exact c (b.elim (fun h => h.1.2.1) (fun h => h.1.2.1)))
  exact all.cast (fun _ _ _ => splitNearby.symm)

theorem splitAdditional : rest pad extend k ↔ reopened pad extend k ∨ doubleNew pad extend k := by
  constructor
  · rintro ⟨ok,no⟩
    obtain ⟨b,d,m|⟨hit,_⟩⟩ := ((outcome _ _ _).mp ok).resolve_left no
    · exact .inl ⟨⟨⟨⟨b,d⟩,forcedC b d no,m.2.1⟩,no⟩,m⟩
    exact .inr ⟨⟨⟨b,d⟩,hit⟩,ok,no⟩
  rintro (⟨⟨⟨⟨b,d⟩,_,_⟩,no⟩,m⟩|h)
  · exact ⟨(outcome _ _ _).mpr (.inr ⟨b,d,.inl m⟩),no⟩
  exact h.2

theorem countedRest : Measured rest ⟨20510,2272,2356,152⟩ := by
  have sum := countReopened.add countNewEnd (fun _ _ _ x y => x.2.2.1 y.1.2.2)
  exact sum.cast (fun _ _ _ => splitAdditional.symm)

theorem editedKey (x : Word) (h : edited pad extend x) : ∃ k, z13.map k = x := by
  have key (u v : Word) (ok : possible pad extend x u v) : ∃ k, z13.map k = x := by
    obtain ⟨_,_,_,⟨l,w,_⟩,_⟩ := ok
    exact ⟨l,w.2.2.2⟩
  have replace (s : Bool) (j : Nat) (ok : replaceAt pad extend s j x) : ∃ k, z13.map k = x := by
    obtain ⟨_,_,_,_,t⟩ := ok
    exact key _ _ t
  rcases h with f|⟨_,_,left⟩|⟨_,_,right⟩
  · rcases (threeSuffice _ _ _).mp f with h|h|h <;> exact replace _ _ h
  · exact key _ _ left
  exact key _ _ right

theorem firstSize (p e : Bool) : Size (nearby p e)
    ((Totals.mk 186563474 71553412 768936460 230999834).value p e) :=
  (countedFirst p e).words _ (fun _ => Iff.rfl) (fun x h => editedKey x (.inl h))

theorem restSize (p e : Bool) : Size (additional p e)
    ((Totals.mk 20510 2272 2356 152).value p e) :=
  (countedRest p e).words _ (fun _ => Iff.rfl) (fun x h => editedKey x h.1)

theorem editSize (p e : Bool) : Size (edited p e)
    ((Totals.mk 186583984 71555684 768938816 230999986).value p e) := by
  have sum := (firstSize p e).union (restSize p e) (fun _ m h => h.2 m)
  have eq (x : Word) : nearby p e x ∨ additional p e x ↔ edited p e x := by
    unfold additional edited
    grind
  cases p <;> cases e <;> exact sum.transport eq

theorem substitutionTotals : SubstitutionTotals :=
  ⟨firstSize false false,firstSize false true,firstSize true false,firstSize true true⟩

theorem additionalTotals : AdditionalTotals :=
  ⟨restSize false false,restSize false true,restSize true false,restSize true true⟩

theorem editTotals : EditTotals :=
  ⟨editSize false false,editSize false true,editSize true false,editSize true true⟩

end Zodiac.Census
