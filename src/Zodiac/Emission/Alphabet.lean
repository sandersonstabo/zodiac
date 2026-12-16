import Zodiac.Distance.Statements

namespace Zodiac.Emission

open Rotation Distance Counting

def assigns (pool s : Word) := Draw s (injects s.eraseDups pool)

def separated (pool : Word) (t : Word × Word) :=
  assigns pool z13 t.1 ∧ assigns pool z32 t.2

def Cardinalities : Prop :=
  ∀ pool : Word, pool.Nodup →
    Size (assigns pool z13) (falling pool.length 8) ∧
    Size (assigns pool z32) (falling pool.length 29) ∧
    Size (assigns pool (z13 ++ z32)) (falling pool.length 32) ∧
    Size (separated pool) (falling pool.length 8 * falling pool.length 29)

def iid (m u n : Nat) : Nat × Nat := (falling m u, m ^ n)

def ratio (m : Nat) (x y xy : Nat × Nat) : Nat × Nat :=
  (xy.1 * x.2 * y.2 * (falling m 8 * falling m 29),
   xy.2 * x.1 * y.1 * falling m 32)

def Tie : Prop :=
  ∀ m, 32 ≤ m →
    let r := ratio m (iid m 8 z13.length) (iid m 29 z32.length)
      (iid m 32 (z13 ++ z32).length)
    r.1 = r.2 ∧ 0 < r.2

def SpecificAlignment : Prop :=
  ∀ m, 32 ≤ m →
    falling m 32 = falling m 29 * falling (m-29) 3 ∧
    falling m 8 = falling m 5 * falling (m-5) 3

end Zodiac.Emission
