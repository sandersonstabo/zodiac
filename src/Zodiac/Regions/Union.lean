import Zodiac.Regions.Statements
import Zodiac.Boxes.Mass

namespace Zodiac.Regions

variable {α : Type} {x : α} {as bs : Family α} {a b : Cell α}

theorem cons (p : Test α) : fits x (p::a) = (p x && fits x a) := by
  simp [fits]

theorem addition (x : α) (as bs : Family α) :
    copies x (as ++ bs) = copies x as + copies x bs := by
  simp [copies]

theorem one (x : α) (a : Cell α) (as : Family α) :
    copies x (a::as) = (if fits x a then 1 else 0) + copies x as := by
  cases h : fits x a <;> simp [copies,h,Nat.add_comm]

theorem outside : Outside := by
  intro α x a b
  induction b generalizing a with
  | nil => simp [fits,copies,cut]
  | cons p ps ih =>
    rw [cut,one,ih,cons,cons,cons]
    cases p x <;> cases fits x a <;> cases fits x ps <;> rfl

theorem subtract (x : α) (as : Family α) (b : Cell α) :
    copies x (difference as b) = if fits x b then 0 else copies x as := by
  induction as with
  | nil => simp [copies,difference]
  | cons a as ih =>
    rw [difference,List.flatMap_cons,← difference,addition,ih,outside,one]
    cases fits x a <;> cases fits x b <;> simp

theorem stripCount : Difference := by
  intro α x as bs
  unfold strip
  induction bs generalizing as with
  | nil => simp [present]
  | cons b bs ih =>
    rw [List.foldl_cons,ih,subtract]
    simp only [present,List.any_cons]
    by_cases h : fits x b <;> simp [h]

theorem positive (x : α) (as : Family α) : present x as ↔ 0 < copies x as := by
  induction as with
  | nil => simp [present,copies]
  | cons a as ih =>
    have step : present x (a::as) = (fits x a || present x as) := rfl
    rw [step,one]
    cases fits x a <;> simp [ih] <;> omega

theorem add (x : α) (as : Family α) (b : Cell α) (small : copies x as ≤ 1) :
    copies x (insert as b) = if present x as || fits x b then 1 else 0 := by
  rw [insert,addition,stripCount,one]
  have zero : copies x ([] : Family α) = 0 := rfl
  have rel := positive x as
  cases h : present x as <;> cases fits x b <;> simp [h,zero] at rel ⊢ <;> omega

theorem fold (x : α) (as bs : Family α) (small : copies x as ≤ 1) :
    copies x (bs.foldl insert as) = if present x as || present x bs then 1 else 0 := by
  induction bs generalizing as with
  | nil =>
    have rel := positive x as
    have e : present x ([] : Family α) = false := rfl
    rw [List.foldl_nil,e,Bool.or_false]
    cases h : present x as <;> simp [h] at rel ⊢ <;> omega
  | cons b bs ih =>
    have h := add x as b small
    have size : copies x (insert as b) ≤ 1 := by rw [h]; split <;> decide
    have exactHit : present x (insert as b) = (present x as || fits x b) := by
      apply Bool.eq_iff_iff.mpr
      rw [positive,h]
      cases present x as <;> cases fits x b <;> decide
    rw [List.foldl_cons,ih _ size,exactHit,Bool.or_assoc]
    rfl

theorem partition : Partition := by
  intro α x rows
  rw [collect,fold x _ _ (by exact Nat.zero_le _)]
  rfl

theorem covers (x : α) (rows : Family α) : present x (collect rows) = present x rows := by
  apply Bool.eq_iff_iff.mpr
  rw [positive,partition]
  cases present x rows <;> decide

theorem sum : Sum := by
  intro α space weight rows
  have clean (x : α) (_ : x ∈ space) : copies x (collect rows) ≤ 1 := by
    rw [partition]
    split <;> decide
  have eq : (fun x => present x rows) = fun x => present x (collect rows) :=
    funext fun x => (covers x rows).symm
  rw [eq]
  exact Boxes.disjoint space weight (collect rows) (fun a x => fits x a) clean

end Zodiac.Regions
