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

theorem distance0 : (((menu true).drop 0).take 7).all (block true) = true := by
  decide +kernel

theorem distance7 : (((menu true).drop 7).take 8).all (block true) = true := by
  decide +kernel

theorem distance15 : (((menu true).drop 15).take 1).all (block true) = true := by
  decide +kernel

theorem distance16 : (((menu true).drop 16).take 1).all (block true) = true := by
  decide +kernel

theorem distance17 : (((menu true).drop 17).take 3).all (block true) = true := by
  decide +kernel

theorem distance20 : (((menu true).drop 20).take 1).all (block true) = true := by
  decide +kernel

theorem distance21 : (((menu true).drop 21).take 4).all (block true) = true := by
  decide +kernel

theorem distance25 : (((menu true).drop 25).take 1).all (block true) = true := by
  decide +kernel

theorem distance26 : (((menu true).drop 26).take 9).all (block true) = true := by
  decide +kernel

theorem distance35 : (((menu true).drop 35).take 12).all (block true) = true := by
  decide +kernel

theorem distance47 : (((menu true).drop 47).take 8).all (block true) = true := by
  decide +kernel

theorem distance55 : (((menu true).drop 55).take 1).all (block true) = true := by
  decide +kernel

theorem distance56 : (((menu true).drop 56).take 9).all (block true) = true := by
  decide +kernel

theorem distance65 : (((menu true).drop 65).take 1).all (block true) = true := by
  decide +kernel

theorem distance66 : (((menu true).drop 66).take 3).all (block true) = true := by
  decide +kernel

theorem distance69 : (((menu true).drop 69).take 1).all (block true) = true := by
  decide +kernel

theorem distance70 : (((menu true).drop 70).take 1).all (block true) = true := by
  decide +kernel

theorem distance71 : (((menu true).drop 71).take 2).all (block true) = true := by
  decide +kernel

theorem distance73 : (((menu true).drop 73).take 2).all (block true) = true := by
  decide +kernel

theorem distance75 : (((menu true).drop 75).take 1).all (block true) = true := by
  decide +kernel

theorem distance76 : (((menu true).drop 76).take 1).all (block true) = true := by
  decide +kernel

theorem distance77 : (((menu true).drop 77).take 1).all (block true) = true := by
  decide +kernel

theorem distance78 : (((menu true).drop 78).take 1).all (block true) = true := by
  decide +kernel

theorem distance79 : (((menu true).drop 79).take 1).all (block true) = true := by
  decide +kernel

theorem distance80 : (((menu true).drop 80).take 2).all (block true) = true := by
  decide +kernel

theorem distance82 : (((menu true).drop 82).take 3).all (block true) = true := by
  decide +kernel

theorem distance85 : (((menu true).drop 85).take 3).all (block true) = true := by
  decide +kernel

theorem distance88 : (((menu true).drop 88).take 12).all (block true) = true := by
  decide +kernel

theorem distance100 : (((menu true).drop 100).take 8).all (block true) = true := by
  decide +kernel

theorem distance108 : (((menu true).drop 108).take 8).all (block true) = true := by
  decide +kernel

theorem distance116 : (((menu true).drop 116).take 2).all (block true) = true := by
  decide +kernel

theorem distance118 : (((menu true).drop 118).take 4).all (block true) = true := by
  decide +kernel

theorem distance122 : (((menu true).drop 122).take 12).all (block true) = true := by
  decide +kernel

theorem distance134 : (((menu true).drop 134).take 1).all (block true) = true := by
  decide +kernel

theorem distance135 : (((menu true).drop 135).take 3).all (block true) = true := by
  decide +kernel

theorem distances : (menu true).all (block true) = true := by
  have chunks : menu true =
      (((menu true).drop 0).take 7) ++
      (((menu true).drop 7).take 8) ++
      (((menu true).drop 15).take 1) ++
      (((menu true).drop 16).take 1) ++
      (((menu true).drop 17).take 3) ++
      (((menu true).drop 20).take 1) ++
      (((menu true).drop 21).take 4) ++
      (((menu true).drop 25).take 1) ++
      (((menu true).drop 26).take 9) ++
      (((menu true).drop 35).take 12) ++
      (((menu true).drop 47).take 8) ++
      (((menu true).drop 55).take 1) ++
      (((menu true).drop 56).take 9) ++
      (((menu true).drop 65).take 1) ++
      (((menu true).drop 66).take 3) ++
      (((menu true).drop 69).take 1) ++
      (((menu true).drop 70).take 1) ++
      (((menu true).drop 71).take 2) ++
      (((menu true).drop 73).take 2) ++
      (((menu true).drop 75).take 1) ++
      (((menu true).drop 76).take 1) ++
      (((menu true).drop 77).take 1) ++
      (((menu true).drop 78).take 1) ++
      (((menu true).drop 79).take 1) ++
      (((menu true).drop 80).take 2) ++
      (((menu true).drop 82).take 3) ++
      (((menu true).drop 85).take 3) ++
      (((menu true).drop 88).take 12) ++
      (((menu true).drop 100).take 8) ++
      (((menu true).drop 108).take 8) ++
      (((menu true).drop 116).take 2) ++
      (((menu true).drop 118).take 4) ++
      (((menu true).drop 122).take 12) ++
      (((menu true).drop 134).take 1) ++
      (((menu true).drop 135).take 3) := by decide +kernel
  rw [chunks]
  simp only [List.all_append,
    distance0,
    distance7,
    distance15,
    distance16,
    distance17,
    distance20,
    distance21,
    distance25,
    distance26,
    distance35,
    distance47,
    distance55,
    distance56,
    distance65,
    distance66,
    distance69,
    distance70,
    distance71,
    distance73,
    distance75,
    distance76,
    distance77,
    distance78,
    distance79,
    distance80,
    distance82,
    distance85,
    distance88,
    distance100,
    distance108,
    distance116,
    distance118,
    distance122,
    distance134,
    distance135,Bool.true_and]

end Zodiac.Correction
