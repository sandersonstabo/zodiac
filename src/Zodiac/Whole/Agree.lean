import Zodiac.Whole.Literals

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

theorem match0 : ((references.drop 0).take 10).map reveal =
    ((proofs.drop 0).take 10) := by decide +kernel

theorem match10 : ((references.drop 10).take 10).map reveal =
    ((proofs.drop 10).take 10) := by decide +kernel

theorem match20 : ((references.drop 20).take 10).map reveal =
    ((proofs.drop 20).take 10) := by decide +kernel

theorem match30 : ((references.drop 30).take 10).map reveal =
    ((proofs.drop 30).take 10) := by decide +kernel

theorem match40 : ((references.drop 40).take 10).map reveal =
    ((proofs.drop 40).take 10) := by decide +kernel

theorem match50 : ((references.drop 50).take 10).map reveal =
    ((proofs.drop 50).take 10) := by decide +kernel

theorem match60 : ((references.drop 60).take 10).map reveal =
    ((proofs.drop 60).take 10) := by decide +kernel

theorem match70 : ((references.drop 70).take 10).map reveal =
    ((proofs.drop 70).take 10) := by decide +kernel

theorem match80 : ((references.drop 80).take 10).map reveal =
    ((proofs.drop 80).take 10) := by decide +kernel

theorem match90 : ((references.drop 90).take 8).map reveal =
    ((proofs.drop 90).take 8) := by decide +kernel

theorem agreesAll : references.map reveal = proofs := by
  have split : references =
      ((references.drop 0).take 10) ++
      ((references.drop 10).take 10) ++
      ((references.drop 20).take 10) ++
      ((references.drop 30).take 10) ++
      ((references.drop 40).take 10) ++
      ((references.drop 50).take 10) ++
      ((references.drop 60).take 10) ++
      ((references.drop 70).take 10) ++
      ((references.drop 80).take 10) ++
      ((references.drop 90).take 8) := by decide +kernel
  rw [split]
  simp only [List.map_append,
    match0,
    match10,
    match20,
    match30,
    match40,
    match50,
    match60,
    match70,
    match80,
    match90]
  rfl

end Zodiac.Whole
