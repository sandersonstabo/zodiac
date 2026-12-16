import Zodiac.Keyboard.Unused

namespace Zodiac.Keyboard

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

variable {α β : Type} {n j m : Nat} {xs : List α} {ys : List β}

theorem leading (a : α) {ps : List (List α)} (nd : ps.Nodup) : (ps.map (a :: ·)).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.nodup_cons] at nd
    refine List.nodup_cons.mpr ⟨?_,ih nd.2⟩
    simpa using nd.1

theorem group (f : α → List (List α)) (nd : xs.Nodup)
    (valid : ∀ a ∈ xs, (f a).Nodup) :
    (xs.flatMap fun a => (f a).map (a :: ·)).Nodup := by
  induction xs with
  | nil => simp
  | cons a us ih =>
    rw [List.flatMap_cons,List.nodup_append]
    obtain ⟨na,nt⟩ := List.nodup_cons.mp nd
    refine ⟨leading _ (valid a List.mem_cons_self),ih nt (fun b m => valid b (List.mem_cons_of_mem _ m)),?_⟩
    intro p m q n eq
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨b,hb,t⟩ := List.mem_flatMap.mp n
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp t
    exact na ((List.cons.inj eq).1.symm ▸ hb)

variable [DecidableEq α] {p : List α}

theorem drawn (n : Nat) (nd : xs.Nodup) : (draws n xs).Nodup := by
  induction n generalizing xs with
  | zero => simp [draws]
  | succ n ih =>
    rw [draws]
    exact group _ nd (fun a _ => ih (nd.erase a))

theorem permutation (size : xs.length = n) : p ∈ draws n xs ↔ p.Perm xs := by
  induction n generalizing xs p with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp size
    simp [draws]
  | succ n ih =>
    constructor
    · intro m
      obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp m
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
      have t : (xs.erase a).length = n := by rw [List.length_erase_of_mem ha,size]; omega
      exact ((ih t).mp hw).cons a |>.trans (List.perm_cons_erase ha).symm
    intro perm
    cases p with
    | nil =>
      have h := perm.length_eq
      simp [size] at h
    | cons a p =>
      have m := perm.mem_iff.mp List.mem_cons_self
      have t : (xs.erase a).length = n := by rw [List.length_erase_of_mem m,size]; omega
      have e := perm.erase a
      rw [List.erase_cons_head] at e
      exact List.mem_flatMap.mpr ⟨a,m,List.mem_map.mpr ⟨p,(ih t).mpr e,rfl⟩⟩

theorem allDraws (size : xs.length = n) : total (draws n xs) (fun _ => 1) = fact n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [draws,flat]
    refine Eq.trans (replace (g := fun _ => fact n) ?_) ?_
    · intro a m
      rw [mapped,ih (by rw [List.length_erase_of_mem m,size]; omega)]
    rw [constant,size,fact]

end Zodiac.Keyboard
