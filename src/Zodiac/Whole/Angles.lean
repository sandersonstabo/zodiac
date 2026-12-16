import Zodiac.Whole.Descriptions

namespace Zodiac.Whole

open Rotation Window Inverse
open Forward (Near)
open Grammar (Expr)
open Local (menu joins text headText)

set_option maxRecDepth 32768
set_option maxHeartbeats 98000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {d link : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {q p : Expr} {s : String}

theorem angleFirst0 : (((menu false).drop 0).take 10).flatMap (portion false) =
    [] := by decide +kernel

theorem angleFirst10 : (((menu false).drop 10).take 8).flatMap (portion false) =
    [] := by decide +kernel

theorem angleFirst18 : (((menu false).drop 18).take 8).flatMap (portion false) =
    (angleFirst.drop 0).take 2 := by decide +kernel

theorem angleFirst26 : (((menu false).drop 26).take 8).flatMap (portion false) =
    [] := by decide +kernel

theorem angleFirst34 : (((menu false).drop 34).take 8).flatMap (portion false) =
    (angleFirst.drop 2).take 5 := by decide +kernel

theorem angleFirst42 : (((menu false).drop 42).take 8).flatMap (portion false) =
    (angleFirst.drop 7).take 5 := by decide +kernel

theorem angleFirst50 : (((menu false).drop 50).take 8).flatMap (portion false) =
    [] := by decide +kernel

theorem angleFirst58 : (((menu false).drop 58).take 8).flatMap (portion false) =
    [] := by decide +kernel

theorem angleFirst66 : (((menu false).drop 66).take 8).flatMap (portion false) =
    [] := by decide +kernel

theorem angleFirst74 : (((menu false).drop 74).take 8).flatMap (portion false) =
    (angleFirst.drop 12).take 19 := by decide +kernel

theorem angleFirst82 : (((menu false).drop 82).take 8).flatMap (portion false) =
    [] := by decide +kernel

theorem angleFirst90 : (((menu false).drop 90).take 8).flatMap (portion false) =
    [] := by decide +kernel

theorem angleFirst98 : (((menu false).drop 98).take 8).flatMap (portion false) =
    [] := by decide +kernel

theorem angleFirst106 : (((menu false).drop 106).take 8).flatMap (portion false) =
    (angleFirst.drop 31).take 2 := by decide +kernel

theorem angleFirst114 : (((menu false).drop 114).take 8).flatMap (portion false) =
    [] := by decide +kernel

theorem angleFirst122 : (((menu false).drop 122).take 8).flatMap (portion false) =
    [] := by decide +kernel

theorem angleFirst130 : (((menu false).drop 130).take 8).flatMap (portion false) =
    [] := by decide +kernel

theorem angleFirstOnly : sift false = angleFirst := by
  have chunks : menu false =
      (((menu false).drop 0).take 10) ++
      (((menu false).drop 10).take 8) ++
      (((menu false).drop 18).take 8) ++
      (((menu false).drop 26).take 8) ++
      (((menu false).drop 34).take 8) ++
      (((menu false).drop 42).take 8) ++
      (((menu false).drop 50).take 8) ++
      (((menu false).drop 58).take 8) ++
      (((menu false).drop 66).take 8) ++
      (((menu false).drop 74).take 8) ++
      (((menu false).drop 82).take 8) ++
      (((menu false).drop 90).take 8) ++
      (((menu false).drop 98).take 8) ++
      (((menu false).drop 106).take 8) ++
      (((menu false).drop 114).take 8) ++
      (((menu false).drop 122).take 8) ++
      (((menu false).drop 130).take 8) := by decide +kernel
  rw [sift,chunks]
  simp only [List.flatMap_append,
    angleFirst0,
    angleFirst10,
    angleFirst18,
    angleFirst26,
    angleFirst34,
    angleFirst42,
    angleFirst50,
    angleFirst58,
    angleFirst66,
    angleFirst74,
    angleFirst82,
    angleFirst90,
    angleFirst98,
    angleFirst106,
    angleFirst114,
    angleFirst122,
    angleFirst130]
  rfl

end Zodiac.Whole
