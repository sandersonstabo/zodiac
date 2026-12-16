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

theorem distanceFirst0 : (((menu true).drop 0).take 10).flatMap (portion true) =
    (distanceFirst.drop 0).take 4 := by decide +kernel

theorem distanceFirst10 : (((menu true).drop 10).take 8).flatMap (portion true) =
    (distanceFirst.drop 4).take 29 := by decide +kernel

theorem distanceFirst18 : (((menu true).drop 18).take 8).flatMap (portion true) =
    [] := by decide +kernel

theorem distanceFirst26 : (((menu true).drop 26).take 8).flatMap (portion true) =
    [] := by decide +kernel

theorem distanceFirst34 : (((menu true).drop 34).take 8).flatMap (portion true) =
    [] := by decide +kernel

theorem distanceFirst42 : (((menu true).drop 42).take 8).flatMap (portion true) =
    [] := by decide +kernel

theorem distanceFirst50 : (((menu true).drop 50).take 8).flatMap (portion true) =
    [] := by decide +kernel

theorem distanceFirst58 : (((menu true).drop 58).take 8).flatMap (portion true) =
    [] := by decide +kernel

theorem distanceFirst66 : (((menu true).drop 66).take 8).flatMap (portion true) =
    [] := by decide +kernel

theorem distanceFirst74 : (((menu true).drop 74).take 8).flatMap (portion true) =
    [] := by decide +kernel

theorem distanceFirst82 : (((menu true).drop 82).take 8).flatMap (portion true) =
    (distanceFirst.drop 33).take 21 := by decide +kernel

theorem distanceFirst90 : (((menu true).drop 90).take 8).flatMap (portion true) =
    [] := by decide +kernel

theorem distanceFirst98 : (((menu true).drop 98).take 8).flatMap (portion true) =
    [] := by decide +kernel

theorem distanceFirst106 : (((menu true).drop 106).take 8).flatMap (portion true) =
    [] := by decide +kernel

theorem distanceFirst114 : (((menu true).drop 114).take 8).flatMap (portion true) =
    (distanceFirst.drop 54).take 11 := by decide +kernel

theorem distanceFirst122 : (((menu true).drop 122).take 8).flatMap (portion true) =
    [] := by decide +kernel

theorem distanceFirst130 : (((menu true).drop 130).take 8).flatMap (portion true) =
    [] := by decide +kernel

theorem distanceFirstOnly : sift true = distanceFirst := by
  have chunks : menu true =
      (((menu true).drop 0).take 10) ++
      (((menu true).drop 10).take 8) ++
      (((menu true).drop 18).take 8) ++
      (((menu true).drop 26).take 8) ++
      (((menu true).drop 34).take 8) ++
      (((menu true).drop 42).take 8) ++
      (((menu true).drop 50).take 8) ++
      (((menu true).drop 58).take 8) ++
      (((menu true).drop 66).take 8) ++
      (((menu true).drop 74).take 8) ++
      (((menu true).drop 82).take 8) ++
      (((menu true).drop 90).take 8) ++
      (((menu true).drop 98).take 8) ++
      (((menu true).drop 106).take 8) ++
      (((menu true).drop 114).take 8) ++
      (((menu true).drop 122).take 8) ++
      (((menu true).drop 130).take 8) := by decide +kernel
  rw [sift,chunks]
  simp only [List.flatMap_append,
    distanceFirst0,
    distanceFirst10,
    distanceFirst18,
    distanceFirst26,
    distanceFirst34,
    distanceFirst42,
    distanceFirst50,
    distanceFirst58,
    distanceFirst66,
    distanceFirst74,
    distanceFirst82,
    distanceFirst90,
    distanceFirst98,
    distanceFirst106,
    distanceFirst114,
    distanceFirst122,
    distanceFirst130]
  rfl

end Zodiac.Whole
