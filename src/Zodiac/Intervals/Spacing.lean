import Zodiac.Intervals.Sweep

namespace Zodiac.Intervals

open Counting Profiles

def raw (xs : Cells) (p : Location) := pair 7 6 p ∧ ∀ x ∈ xs, ¬meets p 7 6 x

def openSpace (xs : Cells) := ∃ n, 38 ≤ n ∧ Size (raw xs) n

def five (xs : Cells) := Pick (List.range 32) 5 xs

def Spacing : Prop :=
  Size five 201376 ∧ Size (fun xs => five xs ∧ compulsory xs) 45620 ∧
  Size (fun xs => five xs ∧ compulsory xs ∧ openSpace xs) 408 ∧
  Size (raw actualSites) 51

def slots := windows 7 6

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem countSlots : slots.length = 420 := by decide +kernel

theorem rawCount (xs : Cells) : Size (raw xs) (pack (avoids xs) slots % 511) := by
  rw [tally _ _ (by rw [countSlots]; decide)]
  have nd : slots.Nodup := (cartesianNd List.nodup_range List.nodup_range).filter _
  refine ⟨_,nd.filter _,rfl,?_⟩
  intro p
  simp only [List.mem_filter,slots,inWindows,raw,avoids,List.all_eq_true,Bool.not_eq_true',
    contains,decide_eq_false_iff_not,meets,Precedence.hits,Precedence.covers]

theorem openTest (xs : Cells) :
    (38 ≤ pack (avoids xs) slots % 511) ↔ openSpace xs := by
  constructor
  · exact fun h => ⟨_,h,rawCount xs⟩
  rintro ⟨n,h,hn⟩
  rw [(rawCount xs).unique hn]
  exact h

theorem actualRaw : Size (raw actualSites) 51 := by
  have count := rawCount actualSites
  rw [show pack (avoids actualSites) slots % 511 = 51 by decide +kernel] at count
  exact count

def subtotal : Cells → Nat → State → Nat
  | _,0,s => if forces s then if 38 ≤ s.valid%511 then 201378 else 1 else 0
  | [],_+1,_ => 0
  | j::js,n+1,s => subtotal js (n+1) s + subtotal js n (visit slots s j)

theorem splitTotal (xs : Cells) (n : Nat) (s : State) :
    subtotal xs n s =
      sweep slots forces xs n s + 201377*sweep slots accepts xs n s := by
  induction xs generalizing n s with
  | nil =>
    cases n with
    | zero =>
      rw [subtotal,sweep,sweep,accepts]
      by_cases h : 38 ≤ s.valid % 511 <;> cases forces s <;> simp [h]
    | succ n => simp [subtotal,sweep]
  | cons j xs ih =>
    cases n with
    | zero =>
      rw [subtotal,sweep,sweep,accepts]
      by_cases h : 38 ≤ s.valid % 511 <;> cases forces s <;> simp [h]
    | succ n =>
      rw [subtotal,sweep,sweep,ih,ih]
      omega

def fromFirst : Nat → Cells → Nat
  | 0,_ => 0
  | _+1,[] => 0
  | k+1,x::xs => subtotal xs 4 (visit slots (status slots []) x) + fromFirst k xs

theorem partialSum (k : Nat) (xs : Cells) :
    subtotal xs 5 (status slots []) =
      fromFirst k xs + subtotal (xs.drop k) 5 (status slots []) := by
  induction k generalizing xs with
  | zero => simp [fromFirst]
  | succ k ih =>
    cases xs with
    | nil => simp [fromFirst]
    | cons x xs =>
      rw [fromFirst,List.drop_succ_cons,show subtotal (x::xs) 5 (status slots []) =
        subtotal xs 5 (status slots []) + subtotal xs 4 (visit slots (status slots []) x) by rfl,
        ih xs]
      omega

theorem allFive : Size five 201376 := by
  have h := Profiles.choose (List.range 32) List.nodup_range 5
  rw [show combinations (List.range 32).length 5 = 201376 by decide +kernel] at h
  exact h

theorem counted (val : subtotal (List.range 32) 5 (status slots []) = 45620+201377*408) :
    Spacing := by
  rw [splitTotal] at val
  have a := sweepResult slots forces (List.range 32) List.nodup_range
  have b := sweepResult slots accepts (List.range 32) List.nodup_range
  have cap : sweep slots forces (List.range 32) 5 (status slots []) ≤ 201376 := by
    obtain ⟨xs,nd,n,h⟩ := a
    obtain ⟨ys,_,m,g⟩ := allFive
    rw [←n,←m]
    exact nd.length_le_of_subset (fun x hx => (g x).mpr ((h x).mp hx).1)
  refine ⟨allFive,?_,?_,actualRaw⟩
  · rw [show 45620 = sweep slots forces (List.range 32) 5 (status slots []) by omega]
    apply a.transport
    intro xs
    rw [forces,beq_iff_eq]
    exact and_congr Iff.rfl (mandatory xs)
  rw [show 408 = sweep slots accepts (List.range 32) 5 (status slots []) by omega]
  apply b.transport
  intro xs
  rw [accepts,Bool.and_eq_true,forces,beq_iff_eq,decide_eq_true_eq]
  exact and_congr Iff.rfl (and_congr (mandatory xs) (openTest xs))

end Zodiac.Intervals
