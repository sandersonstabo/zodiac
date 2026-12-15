import Zodiac.Multiplicity.Statements

namespace Zodiac.Multiplicity

open Rotation Counting

variable {P Q : Word → Prop} {m n : Nat}

theorem Enough.one {w : Word} (h : P w) : Enough P 1 :=
  ⟨_,Size.single w,fun _ eq => eq ▸ h⟩

theorem Enough.strengthen (h : Enough P n) (le : m ≤ n) (sub : ∀ w, P w → Q w) :
    Enough Q m := by
  obtain ⟨T,⟨xs,d,len,all⟩,ok⟩ := h
  refine ⟨fun w => w ∈ xs.take m,⟨_,(List.take_sublist _ _).nodup d,?_,fun _ => .rfl⟩,?_⟩
  · rw [List.length_take,len,Nat.min_eq_left le]
  exact fun w hw => sub w (ok w ((all _).mp ((List.take_sublist _ _).subset hw)))

theorem Enough.widen (h : Enough P n) (sub : ∀ w, P w → Q w) : Enough Q n :=
  h.strengthen (Nat.le_refl _) sub

def outputAt (i : Char) (w : Word) := w.getD (z32.idxOf i) ' '

theorem output_value {i : Char} (k : Key Char) (h : i ∈ z32) :
    outputAt i (z32.map k) = k i := by
  have lt := List.idxOf_lt_length_iff.mpr h
  rw [outputAt,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem lt,
    List.getElem_idxOf lt]
  rfl

theorem branches {s : Word} (nd : s.Nodup) (i : Char)
    (step : ∀ a ∈ s, Enough (fun w => P w ∧ outputAt i w = a) n) :
    Enough P (s.length*n) := by
  suffices h : Enough (fun w => P w ∧ outputAt i w ∈ s) (s.length*n) from
    h.widen (fun _ h => h.1)
  induction s with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact ⟨fun _ => False,Size.empty (fun _ h => h),fun _ h => h.elim⟩
  | cons a t ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    obtain ⟨X,left,x⟩ := step a (by simp)
    obtain ⟨Y,right,y⟩ := ih unique (fun b hb => step b (by simp [hb]))
    have separate : ∀ w, X w → Y w → False := by
      intro w hx hy
      exact fresh ((x w hx).2 ▸ (y w hy).2)
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine ⟨_,left.union right separate,?_⟩
    rintro w (hx|hy)
    · exact ⟨(x w hx).1,List.mem_cons.mpr (.inl (x w hx).2)⟩
    exact ⟨(y w hy).1,List.mem_cons_of_mem _ (y w hy).2⟩

end Zodiac.Multiplicity
