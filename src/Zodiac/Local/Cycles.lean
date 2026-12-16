import Zodiac.Local.Statements

namespace Zodiac.Local

open Rotation Window Inverse
open Grammar (Expr Shape choices term fitting connects present)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad d : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {p q : Expr} {m : Shape} {s : String}

variable {profile : Runs.SizeProfile}

theorem yieldCycles (f : cyclic k profile) : cycles profile (z32.map k) := by
  apply (cycleIff k profile).mp
  intro a
  obtain ⟨w,n,e,s⟩ := f a
  rw [← e]
  exact toSteps n s (tripleFree _ sparseLong k a)

theorem domainChar (f : cycles (small pad) y) (g : cycles (large pad) y) (s : copiesAgree y)
    (t : y ⊆ Partial.alphabet) (h : (i,j) ∈ pairs) : atPos y j ∈ domain := by
  have e : small pad (atPos y i) = large pad (atPos y i) :=
    Nat.add_left_cancel ((f _ h).trans (g _ h).symm)
  have l : i < y.length := by rw [s.1]; exact (instances _ h).1
  have z : atPos y i ∈ Partial.alphabet := t (by rw [atIndex l]; exact List.getElem_mem _)
  have test : ∀ a ∈ Partial.alphabet, small pad a = large pad a → a ∈ domain := by
    cases pad <;> decide +kernel
  have p : atPos y i = atPos y j := s.2 _ h
  rw [← p]
  exact test _ z e

theorem repeats (f : cycles (small pad) y) (s : copiesAgree y) (h : atPos y 13 ∈ ['L','S']) :
    atPos y 13 ∈ (y.drop 6).take 7 := by
  have v : (5,13) ∈ pairs := by decide +kernel
  have b : atPos y 5 = atPos y 13 := s.2 _ v
  have e : (y.take 5).count (atPos y 5) + small pad (atPos y 5) =
      (y.take 13).count (atPos y 5) := f _ v
  have m : ∀ c ∈ ['L','S'], 1 < small pad c := by cases pad <;> decide +kernel
  have g := m _ h
  have l : 5 < y.length := by rw [s.1]; decide
  have n : (y.take 13) = (y.take 5 ++ [atPos y 13]) ++ (y.drop 6).take 7 := by
    rw [show 13 = 6 + 7 from rfl,List.take_add,← b,atIndex l,
      show 6 = 5 + 1 from rfl,List.take_succ_eq_append_getElem l]
  rw [b,n,List.count_append,List.count_append,List.count_singleton_self] at e
  apply List.one_le_count_iff.mp
  omega

theorem upper (f : cyclic k (small pad)) (h : k 'C' ∈ domain) (g : k '9' ∈ domain)
    (t : k 'O' ∈ domain) : (z32.map k).count 'A' ≤ 4 := by
  have j : z32.Perm (z32.eraseDups ++ ['C','9','O']) := by decide +kernel
  have b : ∀ x ∈ domain, x ≠ 'A' := by decide +kernel
  have a : 'A' ∉ ['C','9','O'].map k := by
    simp [Ne.symm (b _ h),Ne.symm (b _ g),Ne.symm (b _ t)]
  rw [(j.map k).count_eq,List.map_append,List.count_append,List.count_eq_zero_of_not_mem a,Nat.add_zero]
  obtain ⟨w,_,e,s⟩ := f 'A'
  have le : (project k 'A' z32.eraseDups).length ≤ w.length := by
    apply List.Nodup.length_le_of_subset
    · exact List.Sublist.nodup (List.filter_sublist) (by decide +kernel : z32.eraseDups.Nodup)
    · intro c u
      apply mem_fragment s
      have eq : z32.eraseDups ⊆ z32 := by decide +kernel
      have r := List.mem_filter.mp u
      exact List.mem_filter.mpr ⟨eq r.1,r.2⟩
  have z := rankCount k 'A' z32.eraseDups z32.eraseDups.length
  rw [rank,List.take_length,List.take_of_length_le (by simp)] at z
  rw [← z]
  rw [e,show small pad 'A' = 4 by cases pad <;> decide +kernel] at le
  exact le

theorem applies : Applies := by
  rintro pad y ⟨k,rfl,b,f,g⟩
  have m := markOrder k
  have v := yieldCycles f
  have r := domainChar v (yieldCycles g) m b (i:=5) (j:=13) (by decide +kernel)
  have c := domainChar v (yieldCycles g) m b (i:=0) (j:=25) (by decide +kernel)
  have n := domainChar v (yieldCycles g) m b (i:=1) (j:=31) (by decide +kernel)
  exact ⟨m.1,r,c,n,m.2 (5,13) (by decide +kernel),repeats v m,upper f c n r⟩

end Zodiac.Local
