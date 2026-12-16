import Zodiac.Ends.Statements

namespace Zodiac.Ends

open Rotation Marginal Counting

def oldest := (symbols (include_str "../../../data/raw/z408.txt")).eraseDups

def common := project (project shared before) oldest

def firstAt (xs cs : Word) := cs.map fun c => xs.idxOf c + 1

def Chronology : Prop :=
  common = "AEzM".toList ∧ firstAt z13 common = [1,2,4,8] ∧
  project oldest common = "MAEz".toList ∧ project before common = "EMzA".toList ∧
  project finalOrder common = "AMEz".toList ∧
  predict oldest common = "zEAM".toList ∧ predict oldest common ≠ project before common ∧
  predict before common = project initial common ∧ predict initial common = project finalOrder common ∧
  reduced initial common ≠ project finalOrder common

def swaps : Word → List Word
  | a::b::xs => (b::a::xs)::(swaps (b::xs)).map (a::·)
  | _ => []

def near (xs : Word) := xs :: swaps xs

def incoming := predict before initial

def outgoing := project finalOrder initial

def legal := selection initial 8

def follows (s : Word) := project s before ∈ near incoming

def succeeds (s : Word) := predict s outgoing == outgoing

def agreement (s : Word) := legal s ∧ follows s ∧ succeeds s

def exactPair (s : Word) := agreement s ∧ project s before = incoming

def profile (s : Word) := (initial.zip s).all fun p => z13.count p.1 == z13.count p.2

def fixed (s : Word) := (initial.zip s).all fun p => !("z0[".toList.contains p.1) || p.1 == p.2

def Labelings : Prop :=
  Size legal 40320 ∧
  Size (fun s => legal s ∧ follows s) 336 ∧
  Size agreement 17 ∧
  Size exactPair 5 ∧
  Size (fun s => agreement s ∧ fixed s) 2 ∧
  (∀ s, agreement s ∧ profile s ↔ s = initial) ∧
  fixed initial

def Denominators : Prop :=
  Size (fun s => legal s ∧ profile s) 144 ∧
  Size (fun s => legal s ∧ fixed s) 120 ∧
  Size (fun s => legal s ∧ profile s ∧ fixed s) 12

def Exchanges : Prop := ∀ s t, t ∈ near s ↔
  t = s ∨ ∃ x y : Char, ∃ a b : Word, s = a ++ x::y::b ∧ t = a ++ y::x::b

end Zodiac.Ends
