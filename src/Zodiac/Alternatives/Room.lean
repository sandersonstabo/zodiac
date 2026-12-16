import Zodiac.Alternatives.Intervals

namespace Zodiac.Alternatives

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

def middle := interval 1 25
def ending := "ELzP".toList

def room (l : Key Char) :=
  l 'C' = 'N' → l '9' = 'T' →
    let w := middle.map l
    8 ≤ w.count 'N' + w.count 'T' + w.count ' '

instance (l : Key Char) : Decidable (room l) := by
  unfold room
  infer_instance

theorem once (h : w.Nodup) (a : Char) : w.count a ≤ 1 := by
  induction w with
  | nil => simp
  | cons c v ih =>
    obtain ⟨off,short⟩ := List.nodup_cons.mp h
    by_cases same : c = a
    · subst c
      simp [List.count_eq_zero_of_not_mem off]
    simpa [List.count_cons,same] using ih short

theorem endingFree (w : witness k extend x) : (ending.map k).Nodup := by
  have n : ("ENz0".toList.map k).Nodup :=
    ndMap (by decide +kernel) (fun a ha b hb => w.2.1 a
      ((by decide +kernel : "ENz0".toList ⊆ z13) ha) b ((by decide +kernel : "ENz0".toList ⊆ z13) hb))
  change [k 'E',k 'L',k 'z',k 'P'].Nodup
  obtain ⟨_,v,t,_⟩ := Inverse.starts w
  rw [v,t]
  exact n

theorem combined (sub : includes l k) (u : Word) :
    (u.map k).count 'N' + (u.map k).count 'T' ≤
    (u.map l).count 'N' + (u.map l).count 'T' + (u.map l).count ' ' := by
  induction u with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons,List.count_cons,beq_iff_eq]
    rcases sub c with off|on
    · rw [off]
      by_cases n : k c = 'N'
      · rw [n]; simp <;> omega
      by_cases t : k c = 'T' <;> simp [n,t] <;> omega
    rw [on]
    omega

theorem enough (sub : includes l k) (w : witness k extend x) (f : fits k late) : room l := by
  intro n t
  have first : k 'C' = 'N' := (Or.resolve_left (sub 'C') (by rw [n]; decide +kernel)).symm.trans n
  have second : k '9' = 'T' := (Or.resolve_left (sub '9') (by rw [t]; decide +kernel)).symm.trans t
  have g := ((fitsIff w.2.1 (p:=late) (monotone (pad := false)).2.1.2).mp f).1
  have a := actualGap g (d:=(0,25)) (by decide +kernel)
  have b := actualGap g (d:=(1,31)) (by decide +kernel)
  change ((interval 0 25).map k).count (k 'C') = late (k 'C') at a
  change ((interval 1 31).map k).count (k '9') = late (k '9') at b
  rw [show interval 0 25 = 'C' :: middle by decide +kernel,List.map_cons,first,
    show late 'N' = 5 by decide +kernel,List.count_cons] at a
  rw [show interval 1 31 = middle ++ ('C' :: ending) ++ ['W'] by decide +kernel,
    List.map_append,List.map_append,List.map_cons,List.map_cons,List.map_nil,first,second,
    show late 'T' = 6 by decide +kernel,List.count_append,List.count_append,List.count_cons,
    List.count_singleton] at b
  simp only [show ('N' == 'T') = false by decide +kernel,beq_self_eq_true,
    Bool.false_eq_true,ite_true,ite_false] at a b
  have one := once (endingFree w) 'T'
  have two := combined sub middle
  dsimp only
  split at b <;> omega

end Zodiac.Alternatives
