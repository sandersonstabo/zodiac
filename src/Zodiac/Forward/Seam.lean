import Zodiac.Forward.Left

namespace Zodiac.Forward

open Rotation Runs Counting Window Inverse Terms
open Grammar (Expr choices term)

set_option maxRecDepth 8192
set_option maxHeartbeats 94000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b : Char}
variable {q p : Expr} {d : String}

theorem placeHead (s : simultaneous pad extend x y) (h : Terms.position y u i)
    (e : front q = u ++ [a]) : 19 ≤ i+u.length := by
  have eq := congrArg List.dropLast e
  rw [List.dropLast_concat,firstForm,List.dropLast_append_of_ne_nil (singulars false _).2] at eq
  have ends : ∀ b ∈ [true,false], (ending false b).dropLast =
      "RADIA".toList ++ if b then ['N'] else [] := by decide +kernel
  rw [ends _ (flagList _),← List.append_assoc] at eq
  rw [← eq] at h ⊢
  have bound : ∀ n ∈ locations false "RADIA".toList, 14 ≤ n := by decide +kernel
  have t := bound _ (lowerLocated s (Grammar.core h))
  have n : "RADIA".toList.length = 5 := by decide +kernel
  simp only [List.length_append,n]
  omega

theorem placeFoot (s : simultaneous pad extend x y) (h : Terms.position y u i)
    (e : tail d p = b::u) (hd : d ∈ joins) : i+2 ≤ 21 := by
  have eq := congrArg List.tail e
  have alive : d.toList.isEmpty ≠ true :=
    (show ∀ r ∈ joins, r.toList.isEmpty ≠ true by decide +kernel) d hd
  rw [List.tail_cons,tail,List.tail_append,ite_eq_right alive] at eq
  rw [← eq] at h
  have lo := lowerLocated s (Grammar.core (splitPos h).2)
  simp only [ite_true,(Grammar.bands false).2] at lo
  have endb : ∀ n ∈ [3,9,11,14,15,16,17,18,19,20,21], n ≤ 21 := by decide +kernel
  have n : 2 ≤ d.toList.tail.length :=
    (show ∀ t ∈ joins, 2 ≤ t.toList.tail.length by decide +kernel) d hd
  have := endb _ lo
  omega

theorem cross (s : simultaneous pad extend x y) (h : Terms.position y w i)
    (e : seam (front q) (tail d p) w) (hd : d ∈ joins) : False := by
  obtain ⟨l,r,a,b,f,g,rfl⟩ := e
  have lo := placeHead s (splitPos h).1 f
  have front : Terms.position y (l ++ [b,a] ++ r) i := by rw [List.append_assoc]; exact h
  have hi := placeFoot s (splitPos front).2 g hd
  simp only [List.length_append,List.length_cons,List.length_nil] at hi
  omega

end Zodiac.Forward
