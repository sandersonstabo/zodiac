import Zodiac.Exchanges.Statements

namespace Zodiac.Exchanges

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}
open Alternatives

variable {z : Word} {m : Shape}

theorem fixedEight (s : witness k extend x) (f : fits k p)
    (n : p 'O' = 4) (bound : ∀ c, p c ≤ 7)
    (a : Terms.position (z32.map k) ("TWO".toList ++ distance) 11) : k 'k' = 'O' ∧ k 'f' = 'O' := by
  have len : (z32.map k).length = 32 := (markOrder k).1
  have t : k '8' = 'T' := (relative (j:=0) a len (by decide +kernel)).trans (by decide +kernel)
  have w : k '?' = 'W' := (relative (j:=1) a len (by decide +kernel)).trans (by decide +kernel)
  have o : k 'O' = 'O' := (relative (j:=2) a len (by decide +kernel)).trans (by decide +kernel)
  have cyclic := ((fitsIff s.2.1 bound).mp f).1
  have h := actualGap cyclic (d:=(5,13)) (by decide +kernel)
  change ((interval 5 13).map k).count (k 'O') = p (k 'O') at h
  have eq : interval 5 13 = ['O','k'] ++ ['[','A','M'] ++ ['f','8','?'] := by decide +kernel
  rw [eq,List.map_append,List.map_append,o,n,List.count_append,List.count_append] at h
  have distinct : (['[','A','M'].map k).Nodup :=
    ndMap (by decide +kernel) (fun u hu v hv =>
      s.2.1 u ((by decide +kernel : ['[','A','M'] ⊆ z13) hu)
        v ((by decide +kernel : ['[','A','M'] ⊆ z13) hv))
  have one := once distinct 'O'
  change ([k 'O',k 'k'].count 'O' + _) + ([k 'f',k '8',k '?'].count 'O') = 4 at h
  generalize (['[','A','M'].map k).count 'O' = qty at h one
  rw [o,t,w,List.count_cons,List.count_singleton,List.count_cons (b:=k 'f'),
    List.count_cons (b:='T'),List.count_singleton] at h
  by_cases c : k 'k' = 'O' <;> by_cases d : k 'f' = 'O' <;>
    simp [c,d] at h ⊢ <;> omega

theorem stays (h : twoReadings extend x y z) (one : change y z r) :
    r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 9 := by
  obtain ⟨⟨k,s,rfl,_⟩,⟨l,u,rfl,_⟩⟩ := h
  have agree : ∀ s ∈ z13, k s = l s := List.map_inj_left.mp (s.2.2.2.trans u.2.2.2.symm)
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    exact one.2.1 (agree '[' (by decide +kernel))
  · rintro rfl
    exact one.2.1 (agree 'A' (by decide +kernel))
  rintro rfl
  exact one.2.1 (agree 'M' (by decide +kernel))

theorem twoOff (mem : m ∈ Alternatives.close) (number : m.2.2.2 = "TWO")
    (h : twoReadings extend x y z) (a : has y m) (b : has z m) (one : change y z r)
    (hi : r < 25) (free : r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 9) : r < 5 := by
  have table : ∀ t ∈ Alternatives.close, t.2.2.2 = "TWO" → t = (20,11,"TEN","TWO") := by decide +kernel
  obtain rfl := table m mem number
  obtain ⟨⟨k,s,rfl,f⟩,⟨l,u,rfl,g⟩⟩ := h
  obtain ⟨e₁,e₂⟩ := fixedEight s f (by decide +kernel) (monotone (pad:=false)).1.2 a.2
  obtain ⟨e₃,e₄⟩ := fixedEight u g (by decide +kernel) (monotone (pad:=false)).2.1.2 b.2
  have c := noInside one (markOrder k) (markOrder l) a.1 b.1
  have d := noInside one (markOrder k) (markOrder l) a.2 b.2
  change r < 20 ∨ 30 ≤ r at c
  change r < 11 ∨ 20 ≤ r at d
  have bad : r ≠ 6 ∧ r ≠ 10 := by
    constructor
    · rintro rfl
      exact one.2.1 (e₁.trans e₃.symm)
    rintro rfl
    exact one.2.1 (e₂.trans e₄.symm)
  have notO := (joined (markOrder k) (markOrder l) one (d:=(5,13)) (by decide +kernel)).2.1
  change 5 ≠ r at notO
  omega

end Zodiac.Exchanges
