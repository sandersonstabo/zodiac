import Zodiac.Precedence.Census
import Zodiac.Direct

namespace Zodiac.Precedence

def matchCell (k : Key Char) (f : Nat → Option Char) :=
  ∀ j c, j < 32 → f j = some c → (z32.map k)[j]? = some c

def mate (j : Nat) : Nat :=
  match j with
  | 0 => 25
  | 25 => 0
  | 1 => 31
  | 31 => 1
  | 5 => 13
  | 13 => 5
  | _ => j

def readout (f : Nat → Option Char) (j : Fin 32) :=
  ((f j.val).or (f (mate j.val))).getD 'A'

def carry (y : Long Char) (j : Fin 13) : Char :=
  match j.val with
  | 0 | 11 => y 8
  | 1 => y 26
  | 3 => y 28
  | 7 | 12 => y 9
  | 9 => y 7
  | _ => 'A'

theorem eqBoth {a b : Option Char} (h : agree a b = true) :
    (a.or b).getD 'A' = (b.or a).getD 'A' := by
  cases a <;> cases b <;> simp [agree] at * <;> assumption

theorem found {f : Nat → Option Char} (ok : passes f = true) : ∃ k, matchCell k f := by
  simp only [passes,Bool.and_eq_true] at ok
  have long : LongRules (readout f) :=
    ⟨eqBoth ok.1.1,eqBoth ok.1.2,eqBoth ok.2⟩
  have fits : ∃ k, Fits k (carry (readout f)) (readout f) :=
    (direct _ _).mpr ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,long,⟨rfl,rfl,rfl,rfl,rfl⟩⟩
  obtain ⟨k,_,key⟩ := fits
  refine ⟨k,?_⟩
  intro j c lt h
  have len : j < z32.length := by rw [sizes.2.1]; exact lt
  have use := key ⟨j,lt⟩
  simp only [longSign,List.getD,readout,List.getElem?_eq_getElem len,h] at use
  rw [List.getElem?_map,List.getElem?_eq_getElem len]
  exact congrArg some use

theorem same {k : Key Char} {f : Nat → Option Char} (h : matchCell k f)
    {x y : Nat} (ix : x < 32) (iy : y < 32) (eq : z32[x]? = z32[y]?) :
    agree (f x) (f y) = true := by
  cases hx : f x with
  | none => simp [agree]
  | some a =>
    cases hy : f y with
    | none => simp [agree]
    | some b =>
      have u := h _ _ ix hx
      have v := h _ _ iy hy
      rw [List.getElem?_map,eq,← List.getElem?_map,v] at u
      simp [agree,Option.some.inj u]

theorem necessary {k : Key Char} {f : Nat → Option Char} (h : matchCell k f) :
    passes f = true := by
  rw [passes,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨same h (by decide) (by decide) rfl,same h (by decide) (by decide) rfl⟩,
    same h (by decide) (by decide) rfl⟩

end Zodiac.Precedence
