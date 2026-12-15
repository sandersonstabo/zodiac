import Zodiac.Lapses.Statements

namespace Zodiac.Lapses

def editRows := (include_str "../../../data/solutions/edits.tsv").toList.splitOn '\n'

def substitutions (row : List Char) : List (Nat × Char × Char) :=
  match row.splitOn '\t' with
  | [label,number,before,after] =>
    let start := number.foldl (fun n d => 10*n + (d.toNat - '0'.toNat)) 0
    if label != "z408".toList then []
    else (before.zip after).zipIdx.flatMap fun ((a,b),i) =>
      let pos := start + ((before.take i).filter (· != '-')).length
      if pos ≤ 272 && a != '-' && b != '-' && a != b then [(pos,a,b)] else []
  | _ => []

def Evidence : Prop :=
  raw.length = 408 ∧ literal.length = 408 ∧
  (key.map Prod.fst).Nodup ∧ key.length = 54 ∧
  ((raw.zip literal).take 272).all (fun v => key.contains v) = true ∧
  editRows.flatMap substitutions = sites ∧
  sites.all (fun v => literal.getD (v.1 - 1) ' ' == v.2.1) = true ∧
  (sites.map Prod.fst).Nodup ∧
  (sites.flatMap (fun v => [v.2.1,v.2.2])).all letters.contains = true

set_option maxHeartbeats 1000000 in
theorem evidence : Evidence := by
  unfold Evidence
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end Zodiac.Lapses
