import Zodiac.Local.Screen

namespace Zodiac.Local

open Rotation Window Inverse
open Grammar (Expr Shape choices term fitting connects present)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad d : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {p q : Expr} {m : Shape} {s : String}

def nineteen : List Row := [
  (8,("ONE",false),"AND",("A",false)),
  (9,("AN",false),"AND",("A",false)),
  (6,("AN",false),"PLUS",("ONE",false)),
  (6,("AN",false),"PLUS",("A",false)),
  (6,("AN",false),"PLUS",("TWO",true)),
  (6,("AN",false),"PLUS",("SIX",true)),
  (6,("AN",false),"PLUS",("TEN",true)),
  (7,("HALF",false),"AND",("A",false)),
  (6,("AHALF",false),"AND",("A",false)),
  (5,("SIX",true),"AND",("A",false)),
  (5,("SIX",true),"PLUS",("A",false)),
  (0,("FORTYSIX",true),"AND",("A",false)),
  (0,("FORTYSIX",true),"PLUS",("A",false)),
  (0,("FIFTYSIX",true),"AND",("A",false)),
  (0,("FIFTYSIX",true),"PLUS",("A",false)),
  (0,("SIXTYSIX",true),"AND",("A",false)),
  (0,("SIXTYSIX",true),"PLUS",("A",false)),
  (0,("POINTSIX",true),"AND",("A",false)),
  (0,("POINTSIX",true),"PLUS",("A",false))]

theorem number : nineteen.Nodup ∧ nineteen.length = 19 := by decide +kernel

theorem reverse : rows true = nineteen := by
  have pieces : menu true =
      (((menu true).drop 0).take 1) ++
      (((menu true).drop 1).take 1) ++
      (((menu true).drop 2).take 2) ++
      (((menu true).drop 4).take 6) ++
      (((menu true).drop 10).take 100) ++
      (((menu true).drop 110).take 28) := by decide +kernel
  have e0 : (((menu true).drop 0).take 1).flatMap (stage true) = (nineteen.drop 0).take 1 := by
    decide +kernel
  have e1 : (((menu true).drop 1).take 1).flatMap (stage true) = (nineteen.drop 1).take 6 := by
    decide +kernel
  have e2 : (((menu true).drop 2).take 2).flatMap (stage true) = (nineteen.drop 7).take 2 := by
    decide +kernel
  have e3 : (((menu true).drop 4).take 6).flatMap (stage true) = [] := by
    decide +kernel
  have e4 : (((menu true).drop 10).take 100).flatMap (stage true) = (nineteen.drop 9).take 8 := by
    decide +kernel
  have e5 : (((menu true).drop 110).take 28).flatMap (stage true) = (nineteen.drop 17).take 2 := by
    decide +kernel
  rw [rows,pieces]
  simp only [List.flatMap_append,e0,e1,e2,e3,e4,e5]
  rfl

theorem forward : rows false = [] := by
  have pieces : menu false =
      (((menu false).drop 0).take 2) ++
      (((menu false).drop 2).take 8) ++
      (((menu false).drop 10).take 100) ++
      (((menu false).drop 110).take 28) := by decide +kernel
  have e0 : (((menu false).drop 0).take 2).flatMap (stage false) = [] := by
    decide +kernel
  have e1 : (((menu false).drop 2).take 8).flatMap (stage false) = [] := by
    decide +kernel
  have e2 : (((menu false).drop 10).take 100).flatMap (stage false) = [] := by
    decide +kernel
  have e3 : (((menu false).drop 110).take 28).flatMap (stage false) = [] := by
    decide +kernel
  rw [rows,pieces]
  simp only [List.flatMap_append,e0,e1,e2,e3]
  rfl

theorem remaining : reduced = four := by
  rw [reduced,reverse]
  decide +kernel

theorem alone : last = [finalRow] := by
  rw [last,remaining]
  decide +kernel

end Zodiac.Local
