import Zodiac.Lapses.Complete
import Zodiac.Lapses.Minimum

namespace Zodiac.Lapses

def isFixed : Step → Bool
  | .given _ => true
  | _ => false

theorem same {xs : List Step} (h : xs.all isFixed = true) (m : Mask) :
    xs.filterMap (read m) = xs.filterMap (read 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := Bool.and_eq_true_iff.mp h
    cases x with
    | given s => simp only [List.filterMap_cons, read, ih hxs]
    | original i s => contradiction
    | replacement i => contradiction

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem constant (l : Char) (hl : l ∈ untouched) (m : Mask) (i : Nat) :
    lane l m i = lane l 0 i := by
  have noEdits : untouched.all (fun u => (trace u).all isFixed) = true := by decide +kernel
  unfold lane
  rw [same (List.all_eq_true.mp noEdits l hl) m]

theorem costD {c : Schedule} (h : valid c 'D') : 2 ≤ debit 'D' (c 'D') := by
  generalize eq : c 'D' = xs
  unfold valid at h
  rw [eq,show pool 'D' = ['f','z'] by decide +kernel] at h
  match xs with
  | [] | [_] | _::_::_::_ => simp at h
  | [a,b] =>
    have casesD : [a,b] = ['f','z'] ∨ [a,b] = ['z','f'] := by
      simp at h
      grind
    rcases casesD with q|q <;> rw [q] <;> decide +kernel

theorem costL {c : Schedule} (h : valid c 'L') : 10 ≤ debit 'L' (c 'L') := by
  generalize eq : c 'L' = xs
  unfold valid at h
  rw [eq,show pool 'L' = ['#','%','B'] by decide +kernel] at h
  match xs with
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at h
  | [a,b,d] =>
    have casesL : [a,b,d] = ['#','%','B'] ∨ [a,b,d] = ['#','B','%'] ∨
        [a,b,d] = ['%','#','B'] ∨ [a,b,d] = ['%','B','#'] ∨
        [a,b,d] = ['B','#','%'] ∨ [a,b,d] = ['B','%','#'] := by
      simp at h
      grind
    rcases casesL with q|q|q|q|q|q <;> rw [q] <;> decide +kernel

theorem remainingBound {c : Schedule} (h : legal c) : 12 ≤ remaining c := by
  have d := costD (h 'D' (List.mem_append_right _ (by simp [untouched])))
  have l := costL (h 'L' (List.mem_append_right _ (by simp [untouched])))
  unfold remaining
  omega

def witness (x : Char) : List Char :=
  if x ∈ letters then standard x else
  match x with
  | 'B' => ['V']
  | 'D' => ['z','f']
  | 'F' => ['J','Q']
  | 'G' => ['R']
  | 'H' => ['M',')']
  | 'K' => ['/']
  | 'L' => ['#','B','%']
  | 'M' => ['q']
  | 'N' => ['O','^','D','(']
  | 'O' => ['X','!','T','d']
  | 'P' => ['=']
  | 'R' => ['t','r','\\']
  | 'U' => ['Y']
  | 'V' => ['c']
  | 'W' => ['A']
  | 'X' => ['j']
  | 'Y' => ['_']
  | _ => []

theorem witnessLegal : legal witness := by
  have all : (letters ++ untouched).all (fun l => decide
      ((witness l).length = (pool l).length ∧ (witness l).Nodup ∧ ∀ s ∈ witness l, s ∈ pool l)) = true :=
    by decide +kernel
  intro l h
  unfold valid
  exact of_decide_eq_true (List.all_eq_true.mp all l h)

theorem untouchedScore : remaining witness = 12 := by decide +kernel

theorem witnessScore (m : Mask) : cost m witness = cost m standard := by
  unfold cost measure
  apply congrArg List.sum
  apply List.map_congr_left
  intro l h
  simp only [atSlot, witness, ite_eq_left h]

theorem fullMinimum : FullMinimum := by
  refine ⟨?_,?_,?_,constant,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro m c h
    have a := recognition.1 m c
    have b := remainingBound h
    unfold complete
    omega
  · intro m
    constructor
    · rintro ⟨c,h,v⟩
      have a := recognition.1 m c
      have b := remainingBound h
      unfold complete at v
      exact (recognition.2.1 m).mp ⟨c,fun l hl => h l (List.mem_append_left _ hl),by omega⟩
    · intro h
      refine ⟨witness,witnessLegal,?_⟩
      have low := maskCheck m
      simp [certified,h] at low
      rw [complete,witnessScore,untouchedScore,low.2]

end Zodiac.Lapses
