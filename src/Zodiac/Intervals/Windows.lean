import Zodiac.Intervals.Digits
import Zodiac.Columns.Population
import Zodiac.Precedence.Criterion

namespace Zodiac.Intervals

open Counting Profiles Precedence

def windows (n m : Nat) :=
  (cartesian (List.range (33-n)) (List.range (33-m))).filter fun p =>
    decide (p.1+n ≤ p.2 ∨ p.2+m ≤ p.1)

def units := (windows 7 6).filter fun p =>
  passes (stamp p.1 p.2 "RADIANS".toList "INCHES".toList)

def longer := windows 10 9

def contains (p : Location) (n m j : Nat) :=
  decide ((p.1 ≤ j ∧ j < p.1+n) ∨ (p.2 ≤ j ∧ j < p.2+m))

def avoids (xs : Cells) (p : Location) := xs.all fun j => !contains p 7 6 j

def one (xs : Cells) (p : Location) := xs.any fun j => contains p 10 9 j

def two (xs : Cells) (p : Location) :=
  xs.any fun i => contains p 10 9 i && xs.any fun j => i != j && contains p 10 9 j

theorem inWindows (n m : Nat) (p : Location) :
    p ∈ windows n m ↔ pair n m p := by
  simp only [windows,List.mem_filter,cartesianMem,List.mem_range,decide_eq_true_eq,pair,apart]
  omega

theorem inUnits (p : Location) :
    p ∈ units ↔ placed "RADIANS".toList "INCHES".toList p.1 p.2 := by
  rw [units,List.mem_filter,inWindows]
  constructor
  · rintro ⟨⟨a,b,s⟩,ok⟩
    exact (criterion _ _ _ _ a b s).mpr ok
  intro h
  have a : p.1+7 ≤ 32 := h.2.choose_spec.1.1
  have b : p.2+6 ≤ 32 := h.2.choose_spec.2.1
  exact ⟨⟨a,b,h.1⟩,(criterion _ _ _ _ a b h.1).mp h⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem countUnits : units.length = 350 := by decide +kernel

theorem countLonger : longer.length = 210 := by decide +kernel

theorem unitSize (xs : Cells) : Size (outside xs) (pack (avoids xs) units % 511) := by
  rw [tally _ _ (by rw [countUnits]; decide)]
  have nd : units.Nodup :=
    ((cartesianNd List.nodup_range List.nodup_range).filter _).filter _
  refine ⟨_,nd.filter _,rfl,?_⟩
  intro p
  simp only [List.mem_filter,inUnits,outside,avoids,List.all_eq_true,Bool.not_eq_true',
    contains,decide_eq_false_iff_not,meets,hits,covers]

theorem ready (xs : Cells) :
    (38 ≤ pack (avoids xs) units % 511) ↔ flexible xs := by
  constructor
  · exact fun h => ⟨_,h,unitSize xs⟩
  rintro ⟨n,h,hn⟩
  rw [(unitSize xs).unique hn]
  exact h

theorem mandatory (xs : Cells) :
    pack (two xs) longer = pack (fun _ => true) longer ↔ compulsory xs := by
  rw [packed _ _ (by rw [countLonger]; decide)]
  simp only [longer,inWindows,two,List.any_eq_true,Bool.and_eq_true,bne_iff_ne,
    contains,decide_eq_true_eq,compulsory,meets,hits,covers]
  constructor
  · intro h p hp
    obtain ⟨x,hx,v,y,hy,ne,w⟩ := h p hp
    exact ⟨x,hx,y,hy,ne,v,w⟩
  intro h p hp
  obtain ⟨x,hx,y,hy,ne,v,w⟩ := h p hp
  exact ⟨x,hx,v,y,hy,ne,w⟩

end Zodiac.Intervals
