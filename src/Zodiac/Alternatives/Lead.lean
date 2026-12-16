import Zodiac.Alternatives.Classification

namespace Zodiac.Alternatives

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

variable {z : Word} {m : Shape}

def lead (m : Shape) :=
  if m.2.1 = 3 ∨ m.2.1 = 7 ∧ m.2.2.2 = "ONE" then 'N' else if m.2.1 = 7 then 'I' else 'D'

def locates (m : Shape) :=
  let a := m.2.2.1.toList ++ angle
  let b := m.2.2.2.toList ++ distance
  (m.1 ≤ 25 ∧ 25 - m.1 < a.length ∧ atPos a (25 - m.1) = lead m) ∨
  (m.2.1 ≤ 8 ∧ 8 - m.2.1 < b.length ∧ atPos b (8 - m.2.1) = lead m)

instance (m : Shape) : Decidable (locates m) := by unfold locates; infer_instance

theorem firstLetter (mem : m ∈ close ++ further) (h : has y m) (cy : copiesAgree y)
    (e : atPos y 0 = atPos y 8) : atPos y 0 = lead m := by
  have lookup : ∀ s ∈ close ++ further, locates s := by decide +kernel
  rcases lookup m mem with ⟨le,hi,eq⟩|⟨le,hi,eq⟩
  · have at25 := (relative h.1 cy.1 hi).trans eq
    rw [Nat.add_sub_of_le le] at at25
    exact (cy.2 (0,25) (by decide +kernel)).trans at25
  have at8 := (relative h.2 cy.1 hi).trans eq
  rw [Nat.add_sub_of_le le] at at8
  exact e.trans at8

theorem grows (mem : m ∈ close ++ further) : early (lead m) < late (lead m) := by
  have values : ∀ t ∈ close ++ further, early (lead t) < late (lead t) := by decide +kernel
  exact values _ mem

def Replacement : Prop :=
  ∀ extend m x y z j, disjointBlocks m → twoReadings extend x y z →
    has y m → has z m → change y z j →
    2 ≤ j ∧ j < 25 ∧ atPos z j = lead m ∧ atPos z j = atPos y 0 ∧
    (m.2.2.2 = "ONE" → atPos y j = 'H' ∧ j = 6)

theorem reverseChange (h : change y z j) : change z y j :=
  ⟨h.1,h.2.1.symm,fun i b n => (h.2.2 i b n).symm⟩

theorem noInside (h : change y z j) (cy : copiesAgree y) (cz : copiesAgree z)
    (a : Terms.position y w i) (b : Terms.position z w i) : j < i ∨ i+w.length ≤ j := by
  by_cases t : j < i ∨ i+w.length ≤ j
  · exact t
  have f : j-i < w.length := by omega
  have e := (relative a cy.1 f).trans (relative b cz.1 f).symm
  rw [Nat.add_sub_of_le (by omega : i ≤ j)] at e
  exact (h.2.1 e).elim

theorem loses (mem : m ∈ close ++ further) (one : m.2.2.2 = "ONE")
    (cy : copiesAgree y) (cz : copiesAgree z) (e : cycles early y) (l : cycles late z)
    (a : has y m) (b : has z m) (step : change y z j) : atPos y j = 'H' ∧ j = 6 := by
  have which : ∀ t ∈ close ++ further, t.2.2.2 = "ONE" → t.2.1 = 7 := by decide +kernel
  have ay := a.2
  have bz := b.2
  rw [one,which _ mem one] at ay bz
  have h : atPos z 13 = 'H' := (relative (j:=6) bz cz.1 (by decide +kernel)).trans (by decide +kernel)
  have d : atPos z 5 = 'H' := (cz.2 (5,13) (by decide +kernel)).trans h
  have g := increase _ _ _ _ _ cz cy l e (reverseChange step) (5,13) (by decide +kernel)
  simp only [oneMore,d] at g
  obtain ⟨_,first,last,got⟩ := g (by decide +kernel)
  have out := noInside step cy cz ay bz
  have len : ("ONE".toList ++ distance).length = 9 := by decide +kernel
  exact ⟨got,by omega⟩

theorem replacement : Replacement := by
  intro ext m x y z j d h a b step
  obtain ⟨⟨cy,u,e⟩,⟨cz,_,l⟩⟩ := eachSide h
  have mem := allCases d h a b
  have first := firstLetter mem a cy u
  have inc := increase _ _ _ _ _ cy cz e l step (0,25) (by decide +kernel)
  simp only [oneMore,first] at inc
  obtain ⟨_,p,q,c⟩ := inc (grows mem)
  have ne : 1 ≠ j := (joined cy cz step (d:=(1,31)) (by decide +kernel)).2.1
  exact ⟨by omega,q,c,c.trans first.symm,fun v => loses mem v cy cz e l a b step⟩

end Zodiac.Alternatives
