import Zodiac.Statements

namespace Zodiac.Alignment

abbrev Slot := Fin 26
abbrev Shift := Fin 13
abbrev Five (α : Type) := α × α × α × α × α
abbrev Placement := Five Slot
abbrev Pattern := Five Bool

def singles (xs : List Char) := xs.filter fun c => z32.count c == 1

def seat (c : Char) : Slot := Fin.ofNat 26 ((singles z32).idxOf c)

def observed : Placement := (seat 'A', seat 'E', seat 'M', seat '[', seat 'z')

def elements {α : Type} (v : Five α) : List α := [v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2]

def signs (r : Shift) (s : Slot) (d : Nat) :=
  shortSign (Fin.ofNat 13 (s.val + r.val + d))

def exactAt (r : Shift) (c : Char) (s : Slot) := signs r s 0 == c

def nearAt (r : Shift) (c : Char) (s : Slot) :=
  exactAt r c s || signs r s 12 == c || signs r s 1 == c

def tests (f : Char → Slot → Bool) (p : Placement) : Pattern :=
  (f 'A' p.1, f 'E' p.2.1, f 'M' p.2.2.1, f '[' p.2.2.2.1, f 'z' p.2.2.2.2)

def matchesAt (r : Shift) (p : Placement) := tests (exactAt r) p

inductive Quality
  | perfect
  | close
  | four
  deriving DecidableEq

def threshold : Quality → Nat
  | .perfect => 5
  | _ => 4

def Accept (q : Quality) (r : Shift) (p : Placement) : Prop :=
  (elements p).Nodup ∧
  threshold q ≤ (elements (matchesAt r p)).count true ∧
  (q = .close → (elements (tests (nearAt r) p)).all id = true)

def Observation : Prop :=
  singles (z32.take 17) = "J|#k[AMf8?RTG".toList ∧
  singles (z32.drop 17) = "X6FDVj%HELzPW".toList ∧
  (singles z32).Nodup ∧ (singles z32).length = 26 ∧
  (singles z32).filter (fun c => z13.contains c) = "[AMEz".toList ∧
  matchesAt 6 observed = (true,true,true,false,true) ∧
  signs 6 (seat '[') 12 = '[' ∧
  (∀ r, Accept .close r observed ↔ r = 6) ∧
  (∀ r, ¬ Accept .perfect r observed)

def UniqueShift : Prop :=
  ∀ (q t : Quality) (p : Placement) (r s : Shift),
    Accept q r p → Accept t s p → r = s

def Exactly (q : Quality) (n : Nat) : Prop :=
  ∃ ps : List Placement, ps.Nodup ∧ ps.length = n ∧
    ∀ p, p ∈ ps ↔ ∃ r, Accept q r p

def Population : Prop :=
  ∃ ps : List Placement, ps.Nodup ∧ ps.length = 7893600 ∧
    ∀ p, p ∈ ps ↔ (elements p).Nodup

def Census : Prop :=
  Exactly .perfect 1664 ∧ Exactly .close 16016 ∧ Exactly .four 66560

end Zodiac.Alignment
