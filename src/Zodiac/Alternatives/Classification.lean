import Zodiac.Alternatives.List

namespace Zodiac.Alternatives

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

variable {z : Word} {m : Shape}

theorem soloNecessary {s : String} (mem : s ∈ Numbers.names)
    (f : witness k extend x) (e : fits k early) (g : witness l extend x) (h : fits l late)
    (a : Terms.position (z32.map k) (s.toList ++ w) i)
    (b : Terms.position (z32.map l) (s.toList ++ w) i) : (i,s) ∈ options w := by
  apply List.mem_flatMap.mpr
  refine ⟨s,mem,List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr ?_,?_⟩,rfl⟩⟩
  · have bound := a.1
    omega
  exact decide_eq_true ⟨a.1,permits f e (records f a) g h (records g b)⟩

theorem totalPins (w : witness k extend x) (h : has (z32.map k) m) : consistent k (form m) := by
  intro e he
  rcases List.mem_append.mp he with a|b
  · exact records w h.1 e a
  exact records w h.2 e b

theorem allCases (d : disjointBlocks m) (both : twoReadings extend x y z)
    (a : has y m) (b : has z m) : m ∈ close ++ further := by
  obtain ⟨⟨k,f,rfl,e⟩,⟨l,g,rfl,h⟩⟩ := both
  have first := soloNecessary d.1 f e g h a.1 b.1
  have second := soloNecessary d.2.1 f e g h a.2 b.2
  have filters := permits f e (totalPins f a) g h (totalPins g b)
  apply finalists
  apply List.mem_flatMap.mpr
  refine ⟨_,first,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨second,?_⟩,rfl⟩⟩
  exact decide_eq_true ⟨d.2.2,filters⟩

theorem joint : Joint := by
  intro extend m
  constructor
  · rintro ⟨_,d,x,y,z,both,a,b,_⟩
    exact allCases d both a b
  intro mem
  rcases List.mem_append.mp mem with near|far
  · exact ⟨1,driftIff.mp (attains near)⟩
  exact ⟨2,(forties extend m far).2⟩

theorem near : Near := by
  intro extend m
  refine ⟨?_,attains⟩
  intro h
  have mem := (joint extend m).mp ⟨1,driftIff.mp h⟩
  exact (List.mem_append.mp mem).resolve_right (fun far => doubleNeed far h)

end Zodiac.Alternatives
