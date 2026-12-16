import Zodiac.Runs.Last
import Zodiac.Counting.Size

namespace Zodiac.Runs

open Rotation Counting

def fullFit (k : Key Char) (p : SizeProfile) :=
  ∀ b, ∃ w : Word, w.Nodup ∧ w.length = p b ∧ Fragment w (project k b z13) ∧ Fragment w (project k b z32)

def matching (k : Key Char) (x : Word) :=
  alphabetic k ∧ z13.map k = x ∧ ∃ i j, run k i j 3

def flexible (x : Word) :=
  (∃ k, matching k x ∧ fullFit k early) ∧ (∃ k, matching k x ∧ fullFit k late)

def constantKey (x : Word) := ∃ k, matching k x ∧ fullFit k early ∧ fullFit k late

abbrev Trio := Char × Char × Char

def singles := "CGMV".toList
def reserved := "CGMOSV".toList
def active := "ABCDEFGHILMNOPRSTUVWY".toList
def shared := "ADEINORST".toList
def triple (t : Trio) : Word := [t.1,t.2.1,t.2.2]
def base (t : Trio) := (triple t).Nodup ∧ triple t ⊆ singles
def candidates (t : Trio) := active.filter (fun c => !(triple t ++ ['L']).contains c)
def stock (t : Trio) := reserved.filter (fun c => !(triple t).contains c)
def reservedPair (e z : Char) := e ≠ z ∧ e ∈ reserved ∧ z ∈ reserved
def optionPair (t : Trio) (e z : Char) :=
  e ∈ candidates t ∧ z ∈ candidates t ∧ (e = z → e ∈ shared)
def spell (t : Trio) (e z : Char) : Word :=
  [t.1,e,'L',z,t.2.1,'L',t.2.1,t.2.2,t.2.1,'L','L',t.1,t.2.2]
def possible (x : Word) :=
  ∃ t e z, base t ∧ optionPair t e z ∧ spell t e z = x
def retained (x : Word) :=
  ∃ t e z, base t ∧ optionPair t e z ∧ ¬reservedPair e z ∧ spell t e z = x

def RobustCounts : Prop :=
  (∀ x, flexible x ↔ possible x) ∧ (∀ x, constantKey x ↔ retained x) ∧
  Size flexible 6744 ∧ Size constantKey 6600 ∧ Size (fun x => flexible x ∧ ¬constantKey x) 144

instance (t : Trio) : Decidable (base t) := by unfold base; infer_instance
instance (e z : Char) : Decidable (reservedPair e z) := by unfold reservedPair; infer_instance

end Zodiac.Runs
