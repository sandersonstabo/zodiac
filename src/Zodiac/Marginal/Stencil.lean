import Zodiac.Marginal.Edits
import Zodiac.Emission.Matching

namespace Zodiac.Marginal

open Rotation Counting Emission

def stencil (v : PairChoice) : Word := [v.hook,v.right.b,v.right.c,v.e,v.left.a]

def imprint (s : Word) : Word := [7,8,9,26,28].map fun i => s[i]?.getD ' '

def fitsBoth (v : PairChoice) (w : Word) :=
  ∃ k : Key Char, z13.map k = v.plain ∧ z32.map k = w

def LinkTest : Prop :=
  ∀ v w, fitsBoth v w ↔ (∃ k : Key Char, z32.map k = w) ∧ stencil v = imprint w

def Determines : Prop :=
  ∀ a b, proper a → proper b → stencil a = stencil b → a = b

def Possibilities : Prop :=
  Size (fun w => ∃ v, proper v ∧ stencil v = w) 15960

def UniqueExtension : Prop :=
  ∀ w a b, proper a → proper b → fitsBoth a w → fitsBoth b w → a.plain = b.plain

def pinned (m i : Nat) : Wheel := ⟨m,[(0,i)],[],[]⟩
def missed (m : Nat) (used : List Nat) : Wheel := ⟨m,[],[0],used⟩

def SlotCounts : Prop :=
  ∀ m i (used : List Nat), i < m → used.Nodup → (∀ j ∈ used, j < m) →
    Size (pinned m i).legal 1 ∧ Size (missed m used).legal (m - used.length)

end Zodiac.Marginal
