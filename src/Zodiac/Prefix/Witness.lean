import Zodiac.Prefix.Forced

namespace Zodiac.Prefix

open Turns Clues Precedence Rotation

def deck := "N0KAC9J|#Ok[Mf8?RTGX6FDVj%HELzPW".toList

def cost (x : Char) := if x ∈ ['A','I','M','N'] then 4 else 3

def witness (x : Char) : Schedule :=
  let letters := "MOTA?SIXRADINSUUEIGHTINCHES*UNUU".toList
  let key (c : Char) :=
    match letters.getD (deck.idxOf c) ' ' with
    | '*' => x
    | '?' => if x = 'B' then 'F' else 'B'
    | 'U' => if x = 'U' then 'Z' else 'U'
    | d => d
  ⟨key,deck⟩

def works (w : Schedule) (x : Char) :=
  CoversAll w ∧ Matches w.key Anchors.pins ∧ w.key 'E' = x ∧ w.key '[' = 'I' ∧ both skips w = cost x ∧
  (∀ j ∈ List.range 10, (z32.map w.key)[1+j]? = "SIXRADIANS".toList[j]?) ∧
  (∀ j ∈ List.range 11, (z32.map w.key)[14+j]? = "EIGHTINCHES".toList[j]?)

instance (w : Schedule) (x : Char) : Decidable (works w x) := by
  unfold works CoversAll Matches Multiplicity.Upper
  infer_instance

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem witnesses : ∀ x ∈ Partial.alphabet, x ≠ 'O' → works (witness x) x := by decide +kernel

theorem realize (x : Char) (hx : x ∈ Partial.alphabet) (no : x ≠ 'O') (n : Nat) (le : cost x ≤ n) :
    can x 'I' n := by
  obtain ⟨ok,sh,a,b,c,p,q⟩ := witnesses _ hx no
  refine ⟨witness x,["SIX"],["EIGHT"],1,14,⟨ok,sh,?_⟩,a,b,by omega⟩
  exact ⟨by unfold valid; decide +kernel,by unfold valid; decide +kernel,
     confirm (by decide +kernel) p,confirm (by decide +kernel) q,by unfold apart; decide +kernel⟩

end Zodiac.Prefix
