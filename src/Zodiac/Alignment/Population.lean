import Zodiac.Alignment.Blocks

namespace Zodiac.Alignment

def draws (xs : List Slot) : Nat → List (List Slot)
  | 0 => [[]]
  | n+1 => xs.flatMap fun x => (draws (xs.erase x) n).map (x :: ·)

def total (m : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => m * total (m-1) n

theorem draw_count (xs : List Slot) (n : Nat) : (draws xs n).length = total xs.length n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [draws, List.length_flatMap]
    have step : (xs.map fun x => ((draws (xs.erase x) n).map (x :: ·)).length) =
        xs.map (Function.const Slot (total (xs.length-1) n)) := by
      apply List.map_congr_left
      intro a h
      rw [List.length_map, ih, List.length_erase_of_mem h]
      rfl
    rw [step, List.map_const, List.sum_replicate_nat, total]

theorem draw_unique (xs : List Slot) (n : Nat) (d : xs.Nodup) : (draws xs n).Nodup := by
  induction n generalizing xs with
  | zero => simp [draws]
  | succ n ih =>
    apply uniqueUnion d
    · intro a
      exact uniqueImage (ih _ (d.erase a)) fun _ _ eq => (List.cons.inj eq).2
    · intro a b p g h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp g
      obtain ⟨_,_,eq⟩ := List.mem_map.mp h
      exact (List.cons.inj eq).1.symm

theorem in_draws {xs : List Slot} (n : Nat) (d : xs.Nodup) (v : List Slot) :
    v ∈ draws xs n ↔ v.length = n ∧ v.Nodup ∧ ∀ a ∈ v, a ∈ xs := by
  induction n generalizing xs v with
  | zero => cases v <;> simp [draws]
  | succ n ih =>
    cases v with
    | nil => simp [draws]
    | cons a v =>
      simp only [draws, List.mem_flatMap, List.mem_map, List.cons.injEq,
                 List.length_cons, Nat.succ.injEq, List.nodup_cons, List.mem_cons]
      constructor
      · rintro ⟨b,h,u,m,rfl,rfl⟩
        obtain ⟨len,dup,sub⟩ := (ih (d.erase b) u).mp m
        exact ⟨len, ⟨fun k => d.not_mem_erase (sub b k), dup⟩,
          fun t e => e.elim (fun j => j.symm ▸ h) fun k => List.mem_of_mem_erase (sub t k)⟩
      · rintro ⟨len,⟨fresh,dup⟩,sub⟩
        refine ⟨a,sub a (.inl rfl),v,(ih (d.erase a) v).mpr ⟨len,dup,?_⟩,rfl,rfl⟩
        exact fun t h => d.mem_erase_iff.mpr ⟨fun e => fresh (e ▸ h), sub t (.inr h)⟩

def asPlacement : List Slot → Placement
  | [a,e,m,h,z] => (a,e,m,h,z)
  | _ => (0,0,0,0,0)

theorem recover (p : List Slot) (h : p.length = 5) : elements (asPlacement p) = p := by
  match p with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at h
  | [_,_,_,_,_] => rfl

theorem population : Population := by
  let xs := List.finRange 26
  let ps := draws xs 5
  have law (v : List Slot) : v ∈ ps ↔ v.length = 5 ∧ v.Nodup := by
    simp only [ps, xs, in_draws 5 (List.nodup_finRange 26), List.mem_finRange,
      implies_true, and_true]
  refine ⟨ps.map asPlacement, ?_, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (draw_unique xs 5 (List.nodup_finRange 26))
    intro a b x y ne eq
    exact ne ((recover a ((law a).mp x).1).symm.trans
      ((congrArg elements eq).trans (recover b ((law b).mp y).1)))
  · rw [List.length_map, draw_count, List.length_finRange]
    rfl
  · intro p
    rw [List.mem_map]
    constructor
    · rintro ⟨v,h,rfl⟩
      rw [recover v ((law v).mp h).1]
      exact ((law v).mp h).2
    · exact fun h => ⟨elements p, (law _).mpr ⟨rfl,h⟩, rfl⟩

end Zodiac.Alignment
