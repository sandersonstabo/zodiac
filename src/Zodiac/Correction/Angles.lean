import Zodiac.Correction.Tests

namespace Zodiac.Correction

open Rotation Overlap Transfer
open Inverse (atPos)
open Forward (Near fill change clean edits)
open Local (menu joins text headText)
open Grammar (Expr)

set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

variable {w u v t x y z : Word} {a b c : Char} {k : Key Char} {i j n : Nat} {d : Bool}
variable {q r : Expr} {s : String} {p : Slot} {g : Record}
variable {act : Action} {b₀ : Char}

set_option Elab.async false

theorem angle0 : (((menu false).drop 0).take 7).all (block false) = true := by
  decide +kernel

theorem angle7 : (((menu false).drop 7).take 8).all (block false) = true := by
  decide +kernel

theorem angle15 : (((menu false).drop 15).take 1).all (block false) = true := by
  decide +kernel

theorem angle16 : (((menu false).drop 16).take 1).all (block false) = true := by
  decide +kernel

theorem angle17 : (((menu false).drop 17).take 8).all (block false) = true := by
  decide +kernel

theorem angle25 : (((menu false).drop 25).take 1).all (block false) = true := by
  decide +kernel

theorem angle26 : (((menu false).drop 26).take 12).all (block false) = true := by
  decide +kernel

theorem angle38 : (((menu false).drop 38).take 12).all (block false) = true := by
  decide +kernel

theorem angle50 : (((menu false).drop 50).take 8).all (block false) = true := by
  decide +kernel

theorem angle58 : (((menu false).drop 58).take 7).all (block false) = true := by
  decide +kernel

theorem angle65 : (((menu false).drop 65).take 3).all (block false) = true := by
  decide +kernel

theorem angle68 : (((menu false).drop 68).take 1).all (block false) = true := by
  decide +kernel

theorem angle69 : (((menu false).drop 69).take 1).all (block false) = true := by
  decide +kernel

theorem angle70 : (((menu false).drop 70).take 1).all (block false) = true := by
  decide +kernel

theorem angle71 : (((menu false).drop 71).take 2).all (block false) = true := by
  decide +kernel

theorem angle73 : (((menu false).drop 73).take 2).all (block false) = true := by
  decide +kernel

theorem angle75 : (((menu false).drop 75).take 1).all (block false) = true := by
  decide +kernel

theorem angle76 : (((menu false).drop 76).take 2).all (block false) = true := by
  decide +kernel

theorem angle78 : (((menu false).drop 78).take 1).all (block false) = true := by
  decide +kernel

theorem angle79 : (((menu false).drop 79).take 1).all (block false) = true := by
  decide +kernel

theorem angle80 : (((menu false).drop 80).take 2).all (block false) = true := by
  decide +kernel

theorem angle82 : (((menu false).drop 82).take 3).all (block false) = true := by
  decide +kernel

theorem angle85 : (((menu false).drop 85).take 3).all (block false) = true := by
  decide +kernel

theorem angle88 : (((menu false).drop 88).take 12).all (block false) = true := by
  decide +kernel

theorem angle100 : (((menu false).drop 100).take 12).all (block false) = true := by
  decide +kernel

theorem angle112 : (((menu false).drop 112).take 4).all (block false) = true := by
  decide +kernel

theorem angle116 : (((menu false).drop 116).take 4).all (block false) = true := by
  decide +kernel

theorem angle120 : (((menu false).drop 120).take 4).all (block false) = true := by
  decide +kernel

theorem angle124 : (((menu false).drop 124).take 10).all (block false) = true := by
  decide +kernel

theorem angle134 : (((menu false).drop 134).take 3).all (block false) = true := by
  decide +kernel

theorem angle137 : (((menu false).drop 137).take 1).all (block false) = true := by
  decide +kernel

theorem angles : (menu false).all (block false) = true := by
  have chunks : menu false =
      (((menu false).drop 0).take 7) ++
      (((menu false).drop 7).take 8) ++
      (((menu false).drop 15).take 1) ++
      (((menu false).drop 16).take 1) ++
      (((menu false).drop 17).take 8) ++
      (((menu false).drop 25).take 1) ++
      (((menu false).drop 26).take 12) ++
      (((menu false).drop 38).take 12) ++
      (((menu false).drop 50).take 8) ++
      (((menu false).drop 58).take 7) ++
      (((menu false).drop 65).take 3) ++
      (((menu false).drop 68).take 1) ++
      (((menu false).drop 69).take 1) ++
      (((menu false).drop 70).take 1) ++
      (((menu false).drop 71).take 2) ++
      (((menu false).drop 73).take 2) ++
      (((menu false).drop 75).take 1) ++
      (((menu false).drop 76).take 2) ++
      (((menu false).drop 78).take 1) ++
      (((menu false).drop 79).take 1) ++
      (((menu false).drop 80).take 2) ++
      (((menu false).drop 82).take 3) ++
      (((menu false).drop 85).take 3) ++
      (((menu false).drop 88).take 12) ++
      (((menu false).drop 100).take 12) ++
      (((menu false).drop 112).take 4) ++
      (((menu false).drop 116).take 4) ++
      (((menu false).drop 120).take 4) ++
      (((menu false).drop 124).take 10) ++
      (((menu false).drop 134).take 3) ++
      (((menu false).drop 137).take 1) := by decide +kernel
  rw [chunks]
  simp only [List.all_append,
    angle0,
    angle7,
    angle15,
    angle16,
    angle17,
    angle25,
    angle26,
    angle38,
    angle50,
    angle58,
    angle65,
    angle68,
    angle69,
    angle70,
    angle71,
    angle73,
    angle75,
    angle76,
    angle78,
    angle79,
    angle80,
    angle82,
    angle85,
    angle88,
    angle100,
    angle112,
    angle116,
    angle120,
    angle124,
    angle134,
    angle137,Bool.true_and]

end Zodiac.Correction
