import Zodiac.Misprint.Transfer
import Zodiac.Misprint.Certificates

namespace Zodiac.Misprint

def alpha (p : Placement) : Copy := patch p 1 3 8 (eSite p)
def beta (p : Placement) : Copy := fun i => if i = 3 then 'W' else alpha p i
def firstKey (p : Placement) := assign p (alpha p)

def secondFill : Char → Char
  | 'C' => 'X'
  | '9' => 'Y'
  | 'O' => 'Z'
  | _ => 'Q'

def secondKey (p : Placement) : Key Char := fun c =>
  ((book p (beta p)).lookup c).getD (secondFill c)

def different (p : Placement) := long.all fun i =>
  decide (resolve p i = none → firstKey p (alpha p i) ≠ secondKey p (beta p i))

def twice (p : Placement) :=
  test p (beta p) (secondKey p) [1,3,8,eSite p] && different p

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem doubles : survivors.all twice = true := by decide +kernel

theorem exactLetters : ExactLetters := by
  intro p ok
  have yes : p ∈ survivors := List.mem_filter.mpr ⟨includes (permitted ok),decide_eq_true ok⟩
  have inside : eSite p ∈ scenarios p := by unfold scenarios; split <;> simp
  have t := List.all_eq_true.mp (List.all_eq_true.mp check_1_3_8 p yes) _ inside
  have check : test p (alpha p) (firstKey p) [1,3,8,eSite p] = true := t
  obtain ⟨u,r,m⟩ := correct check
  obtain ⟨next,d⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp doubles p yes)
  obtain ⟨v,s,n⟩ := correct next
  exact ⟨fun _ _ h => predicted (permitted ok) h,
    ⟨_,_,_,_,⟨u,m.length_eq⟩,r,⟨v,n.length_eq⟩,s,
      fun i hi => of_decide_eq_true (List.all_eq_true.mp d i hi)⟩⟩

end Zodiac.Misprint
