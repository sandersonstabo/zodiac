import Zodiac.Turns.Four
import Zodiac.Turns.Examples

namespace Zodiac.Turns

open Rotation Partial Covering

def freshen (x a : Char) :=
  if x ≠ a then a else
    match a with
    | 'Z' => 'Y'
    | 'B' | 'F' => 'G'
    | _ => a

def base (x : Char) (deck : Word) (marks : String) (sign : Char) : Schedule :=
  let f := (assign marks).key
  ⟨fun c => if c = sign then x else freshen x (f c),deck⟩

def atFive (x : Char) (i : Nat) :=
  let deck := if x = 'A' then "ANz0KM[C9J|#Okf8?RTGX6FDVj%HLPWE".toList
              else if x = 'S' ∧ i = 21 then "AENz0KM[9J|#Okf8?RTGX6FDVj%HLPWC".toList
              else stock
  let marks := match i with
    | 15 => "A?MNOTNIBFZZRADSZZINCHESZZZZZZZZ"
    | 16 => "A?MNOTNIBFZZRADSZZZINCHESZZZZZZZ"
    | 17 => "A?MNOTNIBFZZRADSZZZZINCHESZZZZZZ"
    | 18 => "A?MNOTNIBFZZRADSZZZZZINCHESZZZZZ"
    | 19 => "A?MNOTNIBFZZRADSZZZZZZINCHESZZZZ"
    | 20 => "A?MNOTNIBFZZRADSZZZZZZZINCHESZZZ"
    | 21 => "A?MNOTNISBZZRADSZZZZZZZZINCHEZZZ"
    | 22 => "A?MNOTNIEBZZRADSZZZZZZZZZINCHZZZ"
    | _  => "A?MNOTNIHBZZRADSZZZZZZZZZZINCSZZ"
  base x deck marks 'E'

def atFinal (y : Char) (i : Nat) :=
  let deck := if y = 'A' then "AENz0KMC9J|#Okf8?RTGX6FDVj%HLPW[".toList else stock
  let marks := match i with
    | 11 => "AIMNOTN?DBZZZHZINCESZZZZZZZRAASZ"
    | 12 => "AIMNOTN?DBZZZCZZINHESZZZZZZRAASZ"
    | 15 => "AIMNOTN?DBZZZFZZZZINCHESZZZRAASZ"
    | 16 => "AIMNOTN?DBZZZFZZZZZINCHESZZRAASZ"
    | 17 => "AIMNOTN?DBZZZFZZZZZZINCHESZRAASZ"
    | _  => "AIMNOTN?DBZZZFZZZZZZZINCHESRAASZ"
  base y deck marks '['

def threshold (x : Char) (i : Nat) := if x ∉ ['A','M','N'] ∧ (i = 21 → x ≠ 'S') then 3 else 4

set_option maxRecDepth 8192
set_option maxHeartbeats 120000000

def initialCase (i : Nat) := ∀ x ∈ alphabet, x ≠ 'O' →
    (i = 22 → x = 'S') → (i = 23 → x = 'E') →
    Exact (atFive x i) x 'I' (5,i) ∧ both skips (atFive x i) ≤ threshold x i

def finalCase (i : Nat) := ∀ y ∈ alphabet, y ≠ 'O' → y ≠ 'N' →
    Exact (atFinal y i) 'I' y (24,i) ∧ both skips (atFinal y i) ≤ 4

instance (i : Nat) : Decidable (initialCase i) := by unfold initialCase; infer_instance
instance (i : Nat) : Decidable (finalCase i) := by unfold finalCase; infer_instance

theorem byStart : ∀ i ∈ [15,16,17,18,19,20,21,22,23], initialCase i := by
  simp
  repeat' first | apply And.intro | as_aux_lemma => decide +kernel

theorem byEnd : ∀ i ∈ [11,12,15,16,17,18], finalCase i := by
  simp
  repeat' first | apply And.intro | as_aux_lemma => decide +kernel

end Zodiac.Turns
