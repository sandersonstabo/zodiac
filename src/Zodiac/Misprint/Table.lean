import Zodiac.Misprint.Common

namespace Zodiac.Misprint

def row (p : Placement) : String :=
  let text := String.ofList (long.map fun i => (resolve p i).getD '.')
  let ways := 8 * (scenarios p).length
  s!"{p.1}\t{p.2}\t{ways}\t{forcedCount p}\t{text}\n"

def Table : Prop :=
  let title := "radians\tinches\tpatterns\tforced\tplain\n"
  let file := include_str "../../../research/results/misprint/forced.tsv"
  file.toList = (title ++ String.join (survivors.map row)).toList

set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem table : Table := by unfold Table; decide +kernel

end Zodiac.Misprint
