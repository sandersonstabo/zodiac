import Zodiac.Exchanges.Totals

namespace Zodiac.Exchanges

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}
open Alternatives

variable {z : Word} {m : Shape}

structure Seed where
  shape : Shape
  pos : Nat
  word : String
  replace : String

def partners (s : Seed) (a : Char) :=
  let z := s.word.toList
  let y := z.set s.pos a
  let e := atPos z 30
  has y s.shape ∧ verified early y e ∧ inferred y e = inferred z e ∧
    change y z s.pos ∧ atPos y s.pos = a

instance (s : Seed) (a : Char) : Decidable (partners s a) := by
  unfold partners has wordBlocks Terms.position change
  infer_instance

def certifies (s : Seed) :=
  let z := s.word.toList
  let e := atPos z 30
  disjointBlocks s.shape ∧ has z s.shape ∧ verified late z e ∧
    atPos z s.pos = lead s.shape ∧ ∀ a ∈ s.replace.toList, partners s a

instance (s : Seed) : Decidable (certifies s) := by
  unfold certifies disjointBlocks Terms.apart has wordBlocks Terms.position
  infer_instance

theorem resultOf {s : Seed} (c : certifies s) (mem : a ∈ s.replace.toList) :
    occurs extend s.shape s.pos a (lead s.shape) := by
  obtain ⟨d,h,g,v,r⟩ := c
  obtain ⟨b,f,same,one,old⟩ := r a mem
  refine ⟨d,_,_,_,⟨realize (monotone (pad:=false)).1.2 f,?_⟩,b,h,one,old,v⟩
  rw [same]
  exact realize (monotone (pad:=false)).2.1.2 g

def includesAll (seeds : List Seed) :=
  ∀ m ∈ Alternatives.close, ∀ a ∈ letters m, ∃ s ∈ seeds, s.shape = m ∧ a ∈ s.replace.toList

instance (seeds : List Seed) : Decidable (includesAll seeds) := by
  unfold includesAll
  infer_instance

theorem full {seeds : List Seed} (valid : ∀ s ∈ seeds, certifies s) (all : includesAll seeds)
    (mem : m ∈ Alternatives.close) (ha : a ∈ letters m) : ∃ j, occurs extend m j a (lead m) := by
  obtain ⟨s,hs,rfl,ok⟩ := all m mem a ha
  exact ⟨_,resultOf (valid s hs) ok⟩

end Zodiac.Exchanges
