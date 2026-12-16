import Zodiac.Covering.Statements
import Zodiac.Catalog.Cover

namespace Zodiac.Covering

open Rotation Catalog

def bits : Word → Nat
  | [] => 0
  | c :: s => 2^c.toNat ||| bits s

def contained (x y : Nat) := (x &&& y) == x

theorem test {s : Word} {i : Nat} :
    (bits s).testBit i = true ↔ ∃ c ∈ s, c.toNat = i := by
  induction s with
  | nil => simp [bits]
  | cons c s ih =>
    simp only [bits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons]
    grind

theorem subsetBits {u v : Word} : contained (bits u) (bits v) = true ↔ u ⊆ v := by
  unfold contained
  rw [beq_iff_eq]
  constructor
  · intro eq c h
    have hu : (bits u).testBit c.toNat = true := test.mpr ⟨c,h,rfl⟩
    have both := congrArg (fun n : Nat => n.testBit c.toNat) eq
    simp only [Nat.testBit_and,hu,Bool.true_and] at both
    obtain ⟨a,ha,same⟩ := test.mp both
    exact Char.toNat_inj.mp same ▸ ha
  intro sub
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases h : (bits u).testBit i with
  | false => rfl
  | true =>
    obtain ⟨a,ha,eq⟩ := test.mp h
    rw [(test (s := v)).mpr ⟨a,sub ha,eq⟩]
    rfl

theorem appendBits (s t : Word) : bits (s ++ t) = bits s ||| bits t := by
  induction s with
  | nil => simp [bits]
  | cons c s ih => simp [bits,ih,Nat.or_assoc]

theorem filterBits (s t : Word) : bits (retain s t) = bits s &&& bits t := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_and]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,test,keep]
  constructor
  · rintro ⟨c,⟨h,j⟩,eq⟩
    exact ⟨⟨c,j,eq⟩,⟨c,h,eq⟩⟩
  rintro ⟨⟨a,h,e⟩,⟨c,g,f⟩⟩
  obtain rfl := Char.toNat_inj.mp (e.trans f.symm)
  exact ⟨a,⟨g,h⟩,e⟩

def routes := cycles.map bits

def accepts (s : Nat) : Bool := routes.any (contained s)

theorem accepts_iff {s : Word} : accepts (bits s) = true ↔ Inside s := by
  simp [accepts,routes,List.any_eq_true,subsetBits,Inside]

end Zodiac.Covering
