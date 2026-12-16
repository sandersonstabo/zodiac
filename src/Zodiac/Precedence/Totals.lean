import Zodiac.Precedence.Arrangements
import Zodiac.Precedence.Values

namespace Zodiac.Precedence

open Counting Numbers

theorem both (p q : Letters) (nonempty : 0 < p.length) :
    Size (fun t : Nat × Nat => placed p q t.1 t.2) (laterCount p q + laterCount q p) := by
  have reverse : Size (fun t : Nat × Nat => ordered q p t.2 t.1) (laterCount q p) := by
    have swap := (oneWay q p).image Prod.swap (by
      intro a _ b _ eq
      simpa using congrArg Prod.swap eq)
    apply swap.transport
    intro t
    constructor
    · rintro ⟨v,h,rfl⟩
      exact h
    exact fun h => ⟨t.swap,h,rfl⟩
  have separate (t : Nat × Nat) (h : ordered p q t.1 t.2) (g : ordered q p t.2 t.1) : False := by
    have hi := h.1
    have hj := g.1
    omega
  apply ((oneWay p q).union reverse separate).transport
  intro t
  constructor
  · rintro (⟨_,h⟩|⟨sep,_,k,h,g⟩)
    · exact h
    exact ⟨.inr sep,k,g,h⟩
  rintro ⟨sep,k,x,y⟩
  rcases sep with first|last
  · exact .inl ⟨first,.inl first,k,x,y⟩
  exact .inr ⟨last,.inl last,k,y,x⟩

theorem overall (back : Bool) : Size (admitted back) (names.map (rowCount back)).sum := by
  let left := fun a => numeralUnit back a "RADIANS"
  let right := fun b => numeralUnit back b "INCHES"
  let test := fun a b => fun t : Nat × Nat => placed (left a) (right b) t.1 t.2
  let total := fun a b => laterCount (left a) (right b) + laterCount (right b) (left a)
  have nd : names.Nodup := by decide +kernel
  have row (a : String) (_ : a ∈ names) :
      Size (fun s : String × Nat × Nat => s.1 ∈ names ∧ test a s.1 s.2) (rowCount back a) := by
    have pos : 0 < (left a).length := by
      unfold left numeralUnit
      rw [List.length_append,show "RADIANS".toList.length=7 from rfl]
      omega
    exact together nd (test a) (total a) (fun b _ => both _ _ pos)
  exact together nd (fun a (s : String × Nat × Nat) => s.1 ∈ names ∧ test a s.1 s.2) (rowCount back) row

theorem totals : Totals := by
  unfold Totals
  rw [← forward,← backward]
  exact ⟨overall false,overall true⟩

end Zodiac.Precedence
