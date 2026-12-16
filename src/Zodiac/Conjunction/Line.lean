import Zodiac.Conjunction.Stock

namespace Zodiac.Conjunction

open Rotation Runs Counting Window Inverse Terms
open Projection (finalSign extras)
open Alternatives (partialKey visible contains records kept)

set_option maxRecDepth 8192
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char}

def beginning (k : Key Char) (form : Option Char) :=
  [k 'A','O','O','E','E',anchor form,center form,k '[',k 'A',k 'M']

def ending (k : Key Char) (last : Char) := [k 'A',k 'E',k 'N',k 'z',k '0',last,'O']

def build (k : Key Char) (form : Option Char) (last : Char) :=
  beginning k form ++ afterM form ++ ending k last

def reading (k : Key Char) (form : Option Char) (extend : Bool) (b : Char) :=
  build k form (finalSign k extend b)

def complete (k : Key Char) (form : Option Char) (extend : Bool) (b : Char) :=
  fromY (reading k form extend b) (k 'K')

theorem emission (k : Key Char) (form : Option Char) (extend : Bool) (b : Char) :
    let l := complete k form extend b
    signs.map l = signs.map k ∧ holdsStart extend l ∧ z13.map l = z13.map k ∧
    z32.map l = reading k form extend b ∧ Projection.order.map l =
      stock (signs.map k) extend b ++ rest form := by
  cases extend <;> cases form <;> exact ⟨rfl,⟨rfl,rfl,rfl,by simp <;> rfl⟩,rfl,rfl,rfl⟩

theorem segment (h : fixedLetters form k) (last : Char) :
    position (build k form last) (target form) (begins form) := by
  cases form with
  | none =>
    obtain ⟨a,m⟩ := h
    refine ⟨by decide +kernel,?_⟩
    rw [build,beginning,a,m]
    rfl
  | some c =>
    obtain ⟨a,m,w⟩ := h
    refine ⟨by change 6 + 19 ≤ 32; decide +kernel,?_⟩
    rw [build,beginning,a,m,w]
    rfl

theorem budget (m : form ∈ menu pad) (h : matchesKey pad extend form k)
    (p : b ∈ reserve) (out : b ∉ signs.map k) :
    let l := complete k form extend b
    alphabetic l ∧ ∀ c, (distinctSigns.map l).count c ≤ sharedSize pad c := by
  intro l
  have c := covered m h p out
  dsimp only at c
  have eq : Projection.order.map l = stock (signs.map k) extend b ++ rest form :=
    (emission k form extend b).2.2.2.2
  rw [← eq] at c
  constructor
  · intro z hz
    have sub : z13 ++ z32 ⊆ Projection.order := by decide +kernel
    exact c.1 (List.mem_map_of_mem (f:=l) (sub hz))
  intro a
  rw [(Projection.arranged.map l).count_eq a]
  exact c.2 a

end Zodiac.Conjunction
