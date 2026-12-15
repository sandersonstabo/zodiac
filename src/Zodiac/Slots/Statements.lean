import Zodiac.Rotation.Statements

namespace Zodiac.Slots

open Rotation

def mark (word : Word) (index : Nat) : Char := word[index]?.getD default

def Periodic (cycle word : Word) (phase : Nat) : Prop :=
  ∀ i < word.length, mark word i = mark cycle ((phase + i) % cycle.length)

def Bounded : Prop :=
  ∀ x y : Word, Common x y ↔
    ∃ cycle, cycle.Nodup ∧ cycle ⊆ x ++ y ∧ cycle.length ≤ x.length + y.length ∧
      Fragment cycle x ∧ Fragment cycle y

def PeriodLimit : Prop :=
  ∀ x y : Word, 0 < x.length + y.length →
    (Common x y ↔ ∃ cycle phase, cycle.Nodup ∧ cycle.length ≤ x.length + y.length ∧
      phase < cycle.length ∧ Periodic cycle x 0 ∧ Periodic cycle y phase)

def TwoFragments : Prop :=
  Common "ABC".toList "CDA".toList ∧
  ∀ cycle, Fragment cycle "ABC".toList → Fragment cycle "CDA".toList → 4 ≤ cycle.length

def Compatible {I A B : Type} (slot : I → B) (written : I → A) (keep : I → Prop) : Prop :=
  ∀ i j, keep i → keep j → (slot i = slot j ↔ written i = written j)

def Labelable {I A B : Type} (slot : I → B) (written : I → A) (keep : I → Prop) : Prop :=
  ∃ label : B → Sum A B, (∀ a b, label a = label b → a = b) ∧
    ∀ i, keep i → label (slot i) = .inl (written i)

def MatchingCriterion : Prop :=
  ∀ {I A B : Type} (slot : I → B) (written : I → A) (keep : I → Prop),
    Compatible slot written keep ↔ Labelable slot written keep

def Unused {I L A : Type} (letter : I → L) (written : I → A) (keep : I → Prop)
    (a : A) (l : L) : Prop := ∀ i, written i = a → letter i = l → ¬keep i

def CrossLetter : Prop :=
  ∀ {I L A B : Type} (letter : I → L) (index : I → B) (written : I → A) (keep : I → Prop),
    Compatible (fun i => (letter i, index i)) written keep →
      ∀ (a : A) (l r : L), l ≠ r →
        Unused letter written keep a l ∨ Unused letter written keep a r

def Realizable {I A B : Type} [DecidableEq A] [DecidableEq B] (sites : List I)
    (slot : I → B) (written : I → A) (budget : Nat) : Prop :=
  ∃ actual : I → Sum A B, (∀ i j, actual i = actual j ↔ slot i = slot j) ∧
    sites.countP (fun i => decide (actual i ≠ .inl (written i))) ≤ budget

def SignBudget : Prop :=
  ∀ {I A B : Type} [DecidableEq A] [DecidableEq B] (sites : List I)
    (slot : I → B) (written : I → A) (budget : Nat),
    Realizable sites slot written budget ↔
      ∃ keep : I → Bool, Compatible slot written (fun i => keep i) ∧
        sites.countP (fun i => !keep i) ≤ budget

def SamePattern {I A : Type} (u v : I → A) : Prop :=
  ∀ i j, u i = u j ↔ v i = v j

def replace {I A : Type} [DecidableEq I] (u : I → A) (k : I) (a : A) :=
  fun i => if i = k then a else u i

def SingleNewSign : Prop :=
  ∀ {I A : Type} [DecidableEq I] (u : I → A) (fresh : A), (∀ i, u i ≠ fresh) →
    ∀ (k : I) (a : A), a ≠ u k →
      ∃ b, b ≠ u k ∧ ((∃ i, u i = b) ∨ b = fresh) ∧ SamePattern (replace u k a) (replace u k b)

def PatternCost : Prop :=
  ∀ {I A B : Type} [DecidableEq A] [DecidableEq B] (sites : List I)
    (slot : I → B) (u v : I → A) (n : Nat), SamePattern u v →
      (Realizable sites slot u n ↔ Realizable sites slot v n)

def Incomplete : Prop :=
  ∀ x y : Word, Common x y → ∀ a ∈ x, a ∉ y → y.Nodup

end Zodiac.Slots
