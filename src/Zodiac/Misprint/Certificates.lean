import Zodiac.Misprint.Construction
import Zodiac.Misprint.Screen

namespace Zodiac.Misprint

def survivors := placements.filter (fun p => decide (possible p))

def volume := (survivors.map (fun p => 8 * (scenarios p).length)).sum

set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

theorem size : survivors.length = 19 ∧ volume = 208 := by decide +kernel

def validates (a n m : Nat) := survivors.all fun p => (scenarios p).all (works p a n m)

set_option Elab.async false

theorem check_1_3_8 : validates 1 3 8 = true := by decide +kernel

theorem check_1_3_13 : validates 1 3 13 = true := by decide +kernel

theorem check_1_11_8 : validates 1 11 8 = true := by decide +kernel

theorem check_1_11_13 : validates 1 11 13 = true := by decide +kernel

theorem check_12_3_8 : validates 12 3 8 = true := by decide +kernel

theorem check_12_3_13 : validates 12 3 13 = true := by decide +kernel

theorem check_12_11_8 : validates 12 11 8 = true := by decide +kernel

theorem check_12_11_13 : validates 12 11 13 = true := by decide +kernel

theorem demonstrated (a n m : Nat) (ha : a ∈ [1,12]) (hn : n ∈ [3,11]) (hm : m ∈ [8,13]) :
    validates a n m = true := by
  simp at ha hn hm
  rcases ha with rfl|rfl <;> rcases hn with rfl|rfl <;> rcases hm with rfl|rfl
  · exact check_1_3_8
  · exact check_1_3_13
  · exact check_1_11_8
  · exact check_1_11_13
  · exact check_12_3_8
  · exact check_12_3_13
  · exact check_12_11_8
  · exact check_12_11_13

theorem permitted {p : Placement} (h : possible p) : layout p := by
  unfold layout
  unfold possible at h
  omega

theorem attainable (p : Placement) (ok : possible p) (a n m e : Nat) (o : options p a n m e) :
    ∃ f k, Correct f k p ∧ Within f k ∧ (mistakes f).Perm [a,n,m,e] := by
  have seen : p ∈ survivors := List.mem_filter.mpr ⟨includes (permitted ok),decide_eq_true ok⟩
  obtain ⟨ha,hn,hm,he⟩ := o
  have yes := List.all_eq_true.mp (demonstrated a n m ha hn hm) p seen
  have pick : e ∈ scenarios p := by
    unfold scenarios eSite
    split <;> simp <;> omega
  exact ⟨_,_,correct (List.all_eq_true.mp yes e pick)⟩

end Zodiac.Misprint
