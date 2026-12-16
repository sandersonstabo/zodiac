import Zodiac.Ends.Prefix

namespace Zodiac.Ends

open Rotation

theorem forces {x : Word} {r : Nat} (h : reverseTest x r) :
    visible x r = 1 ∧ x.getD ((5+r)%13) ' ' = 'A' ∧ x.getD ((6+r)%13) ' ' = 'M' ∧
      x.getD ((21+r)%13) ' ' = 'E' := by
  let caps : List (Nat × Char) := [(8,'A'),(9,'M'),(26,'E')]
  have v := h.2.1 r h.2.2.1
  have f : 4 ≤ visible x r + (caps.filter (sight x r)).length := by
    rw [visible,←List.length_append,←List.filter_append]
    exact h.2.2.2.1
  have le := List.length_filter_le (sight x r) caps
  have len : caps.length = 3 := rfl
  have all := List.length_filter_eq_length_iff.mp
    (show (caps.filter (sight x r)).length = caps.length by omega)
  refine ⟨by omega,?_,?_,?_⟩
  · exact eq_of_beq (all (8,'A') (by decide +kernel))
  · exact eq_of_beq (all (9,'M') (by decide +kernel))
  · exact eq_of_beq (all (26,'E') (by decide +kernel))

theorem rotation {x : Word} {r : Nat} (h : reverseTest x r) :
    r = 6 ∧ 'A' ∈ x.take 1 ∧ x.getD 1 ' ' = 'E' ∧
    x.getD 11 ' ' = 'A' ∧ x.getD 12 ' ' = 'M' ∧ (x.getD 3 ' ' = 'z' ∨ x.getD 10 ' ' = '[') := by
  obtain ⟨v,a,m,e⟩ := forces h
  have len : x.length = 13 := h.1.length_eq
  have cnt : x.count 'E' = 1 := (h.1.count_eq 'E').trans (by decide +kernel)
  have ke : (21+r)%13 < x.length := by rw [len]; omega
  have km : (6+r)%13 < x.length := by rw [len]; omega
  obtain ⟨first,l,u⟩ := sandwich h.2.2.2.2 cnt ke km e m
  have chosen : ∀ t ∈ List.range 13, 0 < (21+t)%13 → (21+t)%13 < (6+t)%13 → t = 6 :=
    by decide +kernel
  have eq := chosen _ h.2.2.1 l u
  subst r
  refine ⟨rfl,first,e,a,m,?_⟩
  have kv : sight x 6 (7,'[') = (x.getD 10 ' ' == '[') := rfl
  have kz : sight x 6 (28,'z') = (x.getD 3 ' ' == 'z') := rfl
  by_cases b : x.getD 10 ' ' = '['
  · exact .inr b
  · left
    by_cases k : x.getD 3 ' ' = 'z'
    · exact k
    have bh : ¬ sight x 6 (7,'[') := by simpa [kv] using b
    have kh : ¬ sight x 6 (28,'z') := by simpa [kz] using k
    rw [visible,fixedSigns,List.filter_cons_of_neg bh,List.filter_cons_of_neg kh] at v
    contradiction

theorem link {x : Word} (d i u v : Nat) (a b : Char)
    (h : i+d < x.length) (f : x.getD i ' ' = a) (g : x.getD (i+d) ' ' = b)
    (m : (u,a) ∈ markedCells original) (n : (v,b) ∈ markedCells original) (t : u+d = v) :
    paired x d := by
  have lim : i < (x.zip (x.drop d)).length := by
    rw [List.length_zip,List.length_drop]
    omega
  have eq : (x.zip (x.drop d))[i] = (a,b) := by
    have e : x.getD (d+i) ' ' = b := by rw [Nat.add_comm d i]; exact g
    rw [List.getElem_zip,List.getElem_drop,getAt (by omega) f,getAt (by omega) e]
  refine List.any_eq_true.mpr ⟨_,m,List.any_eq_true.mpr ⟨_,n,?_⟩⟩
  have mem : (a,b) ∈ x.zip (x.drop d) := List.mem_iff_getElem.mpr ⟨i,lim,eq⟩
  simp [t,mem]

theorem frame : Frame := by
  refine ⟨⟨.refl _,?_,by decide +kernel,by decide +kernel,by decide +kernel⟩,?_⟩
  · unfold separate
    decide +kernel
  intro x r h
  obtain ⟨hr,first,e,a,m,marker⟩ := rotation h
  have len : x.length = 13 := h.1.length_eq
  refine ⟨⟨?_,?_⟩,hr,marker,?_,?_⟩
  · have one : x.take 1 = ['A'] := by
      cases x with
      | nil => contradiction
      | cons c cs => simpa [eq_comm] using first
    rw [show 2 = 1+1 from rfl,List.take_succ_eq_append_getElem (by omega),one,getAt (by omega) e]
    rfl
  · rw [List.drop_eq_getElem_cons (by omega),getAt (by omega) a,
      List.drop_eq_getElem_cons (by omega),getAt (by omega) m,List.drop_eq_nil_of_le (by omega)]
    rfl
  · exact link 1 11 8 9 'A' 'M' (by omega) a m (by decide +kernel) (by decide +kernel) rfl
  · rcases marker with z|b
    · exact link 2 1 26 28 'E' 'z' (by omega) e z (by decide +kernel) (by decide +kernel) rfl
    · exact link 2 10 7 9 '[' 'M' (by omega) b m (by decide +kernel) (by decide +kernel) rfl

end Zodiac.Ends
