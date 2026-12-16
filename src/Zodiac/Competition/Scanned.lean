import Zodiac.Competition.Assignments
import Zodiac.Competition.Census

namespace Zodiac.Competition

open Rotation Partial Counting

def digits :=
  (letter 'N').prod ((letter 'O').prod ((letter 'T').prod ((letter 'M').prod
    ((letter 'A').prod ((letter 'N').prod (any.prod any))))))

def rows (v : Values) :=
  let k := assignment v
  (letter (k 'A')).prod ((letter (k 'E')).prod ((letter (k 'N')).prod
    ((letter (k '0')).prod ((letter (k 'M')).prod ((letter (k '0')).prod (letter (k '[')))))))

def digitCount := one.times (one.times (one.times (one.times (one.times (one.times (all.times all))))))
def rowCount := one.times (one.times (one.times (one.times (one.times (one.times one)))))

theorem digitsCount : digits.summary digitCount :=
  together (single (by decide +kernel : 'N' ∈ alphabet))
    (together (single (by decide +kernel : 'O' ∈ alphabet))
    (together (single (by decide +kernel : 'T' ∈ alphabet))
    (together (single (by decide +kernel : 'M' ∈ alphabet))
    (together (single (by decide +kernel : 'A' ∈ alphabet))
    (together (single (by decide +kernel : 'N' ∈ alphabet)) (together arbitrary arbitrary))))))

theorem exactDigits (v : Values) :
    digits.valid v ↔ Multiplicity.Upper (assignment v) z13 := by
  obtain ⟨z,o,t,m,a,n,e,y⟩ := v
  have input : z13 = ['A','E','N','z','0','K','0','M','0','[','N','A','M'] := by decide +kernel
  simp [digits,Graded.prod,Graded.join,letter,any,Multiplicity.Upper,input,assignment]
  grind

theorem rowsCount (v : Values) (h : digits.valid v) : (rows v).summary rowCount :=
  let u := (exactDigits v).mp h
  together (single (u 'A' (by decide +kernel)))
    (together (single (u 'E' (by decide +kernel)))
    (together (single (u 'N' (by decide +kernel)))
    (together (single (u '0' (by decide +kernel)))
    (together (single (u 'M' (by decide +kernel)))
    (together (single (u '0' (by decide +kernel))) (single (u '[' (by decide +kernel))))))))

theorem exactRows (v : Values) (t : Slots) :
    (rows v).valid t ↔ phrase t ⊆ alphabet := by
  obtain ⟨a,b,c,d,e,f,g⟩ := t
  exact (capitals ..).symm

theorem digitPrice (v : Values) : digits.cost v = mismatches (assignment v) marked := by
  obtain ⟨z,o,t,m,a,n,e,y⟩ := v
  simp [digits,Graded.prod,Graded.join,letter,any,mismatches,marked,tick,assignment]

theorem totalPrice (v : Values) (t : Slots) :
    digits.cost v + (rows v).cost t = charges (assignment v) t := by
  obtain ⟨z,o,h,m,l,n,w,y⟩ := v
  obtain ⟨a,b,c,d,e,f,g⟩ := t
  rw [folded]
  simp only [digits,rows,Graded.prod,Graded.join,letter,any,assignment]
  have flip (i j : Char) : tick i j = tick j i := by simp [tick,eq_comm]
  rw [flip a l,flip b w,flip c m,flip d o,flip e n,flip f o,flip g y]
  omega

theorem scanned : Scanned := by
  constructor
  · apply (reach digitsCount).2.2.transport
    intro v
    rw [keys,Graded.reach,exactDigits,digitPrice]
  apply (reach (combine digitsCount rowsCount)).2.2.transport
  rintro ⟨v,t⟩
  simp [pair,Graded.reach,Graded.join,exactDigits,exactRows,totalPrice,and_assoc]

end Zodiac.Competition
