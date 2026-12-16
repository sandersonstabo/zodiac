import Zodiac.Floating.Gaps

namespace Zodiac.Floating

open Rotation Runs Window Inverse

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {joint : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

theorem twentyFive :
    ((z32.take 25).map k).count a + (tailSigns.map k).count a =
      (z32.eraseDups.map k).count a + ([k 'O']).count a := by
  have p : ((z32.take 25) ++ tailSigns).Perm (z32.eraseDups ++ ['O']) := by decide +kernel
  have q := (p.map k).count_eq a
  rw [List.map_append,List.map_append,List.count_append,List.count_append] at q
  exact q

theorem thirtyOne :
    ((z32.take 31).map k).count a =
      (z32.eraseDups.map k).count a + ([k 'O']).count a + ((z32.take 1).map k).count a := by
  have p : (z32.take 31).Perm (z32.eraseDups ++ ['O'] ++ z32.take 1) := by decide +kernel
  have q := (p.map k).count_eq a
  rw [List.map_append,List.map_append,List.count_append,List.count_append] at q
  exact q

theorem eight :
    (z32.eraseDups.map k).count a = (inner.map k).count a + (outside.map k).count a := by
  have p : z32.eraseDups.Perm (inner ++ outside) := by decide +kernel
  have q := (p.map k).count_eq a
  rwa [List.map_append,List.count_append] at q

end Zodiac.Floating
