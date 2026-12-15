import Zodiac.Catalog.Cover
import Zodiac.Multiplicity.Statements

namespace Zodiac.Grid

open Rotation Catalog Partial Multiplicity Counting

def Fixed (s : Word) (k : Key Char) := frame ⊆ s ∧ s ⊆ glyphs ∧ Upper k s ∧
  ∀ a ∈ alphabet, Inside (project k a s)

def Completes (s : Word) (k l : Key Char) := (∀ i ∈ s, l i = k i) ∧ Cycling l ∧ Upper l (z13 ++ z32)

def Answers (s : Word) (k : Key Char) (w : Word) := ∃ l, Completes s k l ∧ z32.map l = w

def choices (s : Word) (k : Key Char) (i : Char) :=
  if i ∈ s then [k i] else alphabet.filter fun a => decide (Inside (i :: project k a s))

def total (s : Word) (k : Key Char) := (glyphs.map fun i => (choices s k i).length).prod

def Product : Prop :=
  ∀ (s : Word) (k : Key Char), Fixed s k →
    (∀ l, Completes s k l ↔ ∀ i ∈ glyphs, l i ∈ choices s k i) ∧
    Size (Answers s k) (total s k)

def Coffee : Prop :=
  Size (Output Spelling.Example.printed Spelling.Example.target.mask) 139793288198256000

end Zodiac.Grid
