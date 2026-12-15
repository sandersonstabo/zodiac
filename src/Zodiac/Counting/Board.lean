import Zodiac.Counting.Product

namespace Zodiac.Counting

open Rotation Misprint

structure Board where
  text : Word
  pinned : List Mark
  repeaters : Word
  edges : List Mark
  forbidden : Word

namespace Board

variable (b : Board)

def fixed := b.pinned.map Prod.fst

def free := b.text.filter fun x => !b.repeaters.contains x && !b.fixed.contains x

def neighbors (x : Char) := b.repeaters.filter fun y => b.edges.contains (y,x)

def consistent :=
  ∀ m ∈ b.pinned, ∀ v ∈ b.pinned, m.1 = v.1 → m.2 = v.2

def separate :=
  ∀ x ∈ b.free, ∀ a ∈ b.neighbors x, ∀ c ∈ b.neighbors x,
    a ≠ c → (a,c) ∈ b.edges ∨ (c,a) ∈ b.edges

structure Valid (alphabet : Word) : Prop where
  distinct : alphabet.Nodup
  includes : 'E' ∈ alphabet
  covers : ∀ x ∈ b.repeaters, x ∈ b.text ∧ x ≠ '0'
  pin : ∀ m ∈ b.pinned, m.1 ∈ b.text ∧ m.2 ∈ alphabet ∧ (m.2 = 'E' ↔ m.1 = '0')
  zero : '0' ∈ b.fixed
  unique : b.consistent
  distinctR : b.repeaters.Nodup
  distinctF : b.free.Nodup
  apart : b.separate

def independent (g : Key Char) :=
  (∀ x ∈ b.repeaters, g x ≠ 'F') ∨ ∀ x ∈ b.repeaters, g x ≠ 'M'

def obeys (g : Key Char) :=
  ∀ a ∈ b.repeaters, ∀ x ∈ b.repeaters, (a,x) ∈ b.edges → g a ≠ g x

structure Solves (alphabet : Word) (g : Key Char) : Prop where
  values : ∀ x ∈ b.text, g x ∈ alphabet ∧ (g x = 'E' ↔ x = '0')
  pins : ∀ m ∈ b.pinned, g m.1 = m.2
  rule : ∀ a ∈ b.repeaters, g a ∉ b.forbidden
  arcs : ∀ a ∈ b.repeaters, ∀ x ∈ b.text, (a,x) ∈ b.edges → g a ≠ g x
  spare : b.independent g

def fits (x l : Char) : Prop :=
  l ≠ 'E' ∧ l ∉ b.forbidden ∧
    ∀ m ∈ b.pinned, (m.1 = x → l = m.2) ∧ ((x,m.1) ∈ b.edges → l ≠ m.2)

instance (x l : Char) : Decidable (b.fits x l) := by unfold fits; infer_instance

def choices (alphabet : Word) (x : Char) :=
  alphabet.filter fun l => decide (b.fits x l)

structure Core (alphabet : Word) (g : Key Char) : Prop where
  palette : Grid b.repeaters (b.choices alphabet) g
  edges : b.obeys g
  spare : b.independent g

def omitted (g : Key Char) (x : Char) := 'E' :: (b.neighbors x).map g

def range (alphabet : Word) (g : Key Char) (x : Char) :=
  alphabet.filter fun c => !(b.omitted g x).contains c

def rest (alphabet : Word) :=
  (b.free.map (fun x => alphabet.length - ((b.neighbors x).length + 1))).prod

end Board

end Zodiac.Counting
