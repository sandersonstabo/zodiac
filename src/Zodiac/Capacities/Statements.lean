import Zodiac.Inventory.Statements
import Zodiac.Counting.Statements
import Zodiac.Lapses.Statements

namespace Zodiac.Capacities

open Rotation Counting Inventory Alphabet

abbrev Letter := Fin 26
abbrev Reading := List Letter
abbrev Assignment := Word → Letter

inductive Profile
  | free
  | excluding (letters : Word)
  | early
  | late
  | both
  deriving DecidableEq, Repr

def alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList
def letter (i : Letter) := alphabet.getD i.val ' '

def later := ((include_str "../../../data/solutions/z340-key.tsv").toList.splitOn '\n').filterMap fun row =>
  match row with
  | [c,'\t',l] => some (c,l)
  | _ => none

def early (i : Letter) := (Lapses.key.map Prod.snd).count (letter i)
def late (i : Letter) := (later.map Prod.snd).count (letter i)

def closed (g : Word) := g.any fun c => z13.count c > 1

def fits (g : Word) (n : Nat) : Bool := if closed g then g.length == n else g.length ≤ n

def accepts (q : Profile) (g : Word) (a : Letter) :=
  match q with
  | .free => true
  | .excluding letters => !(closed g) || !(letters.contains (letter a))
  | .early => fits g (early a)
  | .late => fits g (late a)
  | .both => fits g (early a) && fits g (late a)

def Limits (q : Profile) (k : Key Letter) :=
  ∀ c ∈ z13, accepts q (classOf k c) (k c) = true

def Admits (link : Bool) (q : Profile) (w : Reading) :=
  ∃ k : Key Letter, (if link then Extendable k else Solo k) ∧ Limits q k ∧ z13.map k = w

def Intersection : Prop :=
  ∀ link w, Admits link .both w ↔ Admits link .early w ∧ Admits link .late w

def Census : Prop :=
  Size (Admits false .free) 129392640000 ∧ Size (Admits true .free) 128970316800 ∧
  Size (Admits false .early) 1181811642 ∧ Size (Admits true .early) 1179219690 ∧
  Size (Admits false .late) 77193696 ∧ Size (Admits true .late) 76473480 ∧
  Size (Admits false .both) 1930448 ∧ Size (Admits true .both) 1858524

def Support : Prop :=
  ∀ c xs, (c,xs) ∈ [('A',"CGLMOSV".toList),('N',"CGLMV".toList),
    ('0',"CGMV".toList),('M',"CGLMV".toList)] →
    ∀ a, a ∈ xs ↔ ∃ k : Key Letter, Extendable k ∧ Limits .both k ∧ letter (k c) = a

end Zodiac.Capacities
