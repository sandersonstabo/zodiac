import Std

namespace Zodiac.Marginal

abbrev Row := Nat → Nat

structure Table where
  e : Row
  k : Row
  h : Row
  ek : Row
  eh : Row
  kh : Row
  ekh : Row

def total (xs : List Nat) (w : Row) := (xs.map w).sum

def entry (w : Table) (i j k : Nat) :=
  if j = i then
    if k = i then w.ekh i else w.ek i * w.h k
  else if k = i then w.eh i * w.k j
  else w.e i * (if k = j then w.kh j else w.k j * w.h k)

def full (xs : List Nat) (w : Table) (i : Nat) :=
  total xs fun j => total xs (entry w i j)

def fast (ys : List Nat) (w : Table) (i : Nat) :=
  w.ekh i + w.ek i * total ys w.h + w.eh i * total ys w.k +
    w.e i * (total ys w.kh +
      (total ys w.k * total ys w.h - total ys (fun j => w.k j * w.h j)))

def Exclusion : Prop :=
  ∀ (xs : List Nat) (a b c : Row), xs.Nodup →
    total xs (fun j => total xs fun k => if k = j then c j else a j * b k) =
      total xs c + (total xs a * total xs b - total xs (fun j => a j * b j))

def Triple : Prop :=
  ∀ (xs : List Nat) (w : Table) (i : Nat), xs.Nodup → i ∈ xs →
    full xs w i = fast (xs.erase i) w i

def Entire : Prop :=
  ∀ (xs : List Nat) (w : Table), xs.Nodup →
    total xs (full xs w) = total xs (fun i => fast (xs.erase i) w i)

end Zodiac.Marginal
