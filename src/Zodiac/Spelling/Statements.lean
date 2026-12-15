import Zodiac.Clues.Masks

namespace Zodiac.Spelling

open Rotation Clues

def Coherent (m : Mask) :=
  ∀ p ∈ m, ∀ q ∈ m, p.1 = q.1 → p.2 = q.2

def Fill (m : Mask) (c : Char) (allowed : Char → Prop) :=
  ∃ b, allowed b ∧ ∀ a, (c,a) ∈ m → a = b

def Reference : Prop :=
  ∀ (signs word : Word), signs.length = word.length →
    ((∃ k : Key Char, signs.map k = word) ↔ Coherent (signs.zip word))

def Restoration : Prop :=
  ∀ (pre post start finish : Word) (c : Char) (allowed : Char → Prop),
    pre.length = start.length → post.length = finish.length →
    ((∃ k : Key Char, (pre ++ c::post).map k = start ++ k c :: finish ∧ allowed (k c)) ↔
      Coherent ((pre ++ post).zip (start ++ finish)) ∧
      Fill ((pre ++ post).zip (start ++ finish)) c allowed)

def Deletion : Prop :=
  ∀ (signs pre post : Word) (discard : Char), signs.length = pre.length + post.length →
    ((∃ k : Key Char, signs.map k = (pre ++ discard::post).eraseIdx pre.length) ↔
      Coherent (signs.zip (pre ++ post)))

def Three (word : Word) :=
  ∃ a b c tail, word.Perm (a::a::b::b::c::c::tail)

def Basis : Prop :=
  ∀ (s : Char) (remaining word : Word) (k : Key Char),
    (s::remaining).Perm z13 → (remaining.map k).Sublist word → Three word

def Filter : Prop :=
  ∀ (left right a b : Word) (s : Char) (k : Key Char),
    (left ++ s::right).Perm z13 → left.map k = a → right.map k = b →
    ∀ extra : Word, Three (a ++ extra ++ b)

end Zodiac.Spelling
