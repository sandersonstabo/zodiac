import Zodiac.Marginal.Displacements
import Zodiac.Marginal.Orders

namespace Zodiac.Ends

open Rotation Counting Marginal

def earlier := symbols (include_str "../../../data/raw/z340.txt")
def initial := z13.eraseDups
def finalOrder := z32.eraseDups
def before := earlier.eraseDups

def alternate : Word → Word → Word
  | [],ys => ys
  | xs,[] => xs
  | a::xs,b::ys => a::b::alternate xs ys

def halves : Word → Word × Word
  | [] => ([],[])
  | [a] => ([a],[])
  | a::b::xs => let z := halves xs; (a::z.1,b::z.2)

def weave (s : Word) := alternate (s.reverse.take ((s.length+1)/2)) (s.take (s.length/2))

def undo (s : Word) := (halves s).2 ++ (halves s).1.reverse

def project (s alphabet : Word) := s.filter alphabet.contains

def predict (s alphabet : Word) := project (weave s) alphabet

def reduced (s alphabet : Word) := weave (project s alphabet)

def variants (s : Word) :=
  [s,s.reverse].flatMap fun x => [x,weave x,undo x].flatMap fun v => [v,v.reverse]

def lastOrder := z13.reverse.eraseDups.reverse
def shared := project initial finalOrder
def startOrders := variants shared
def lastOrders := startOrders ++ variants (project lastOrder finalOrder)
def bothOrders := lastOrders ++ [initial,lastOrder].flatMap fun w =>
  (variants w).map fun s => project s finalOrder

def shifts (s : Word) := (List.range s.length).map fun i => s.drop i ++ s.take i

def cyclic := bothOrders.flatMap shifts

def Distances : Prop :=
  initial = "AENz0KM[".toList ∧ shared = "AEzM[".toList ∧
  [1,2,4,8].map (fun i => z13.getD (i-1) ' ') = "AEzM".toList ∧
  weave initial = "[AMEKN0z".toList ∧ project finalOrder initial = "[AMEz".toList ∧
  predict initial finalOrder = project finalOrder initial ∧
  reduced initial finalOrder = project finalOrder initial ∧
  project initial before = "AENzKM".toList ∧ predict before initial = "AENzMK".toList ∧
  reduced before initial = "AEzNMK".toList

def Inverse : Prop :=
  ∀ s, undo (weave s) = s ∧ weave (undo s) = s

def size (xs : List Word) := xs.eraseDups.length

def preserved (xs : List Word) := (xs.eraseDups.filter Marginal.Ordering.retained).length

def Choices : Prop :=
  size startOrders = 10 ∧ size lastOrders = 18 ∧ size bothOrders = 26 ∧ size cyclic = 70 ∧
  preserved startOrders = 2 ∧ preserved lastOrders = 2 ∧ preserved bothOrders = 2 ∧ preserved cyclic = 4 ∧
  "zAEM[".toList ∉ bothOrders ∧ "zAEM[".toList ∈ cyclic

end Zodiac.Ends
