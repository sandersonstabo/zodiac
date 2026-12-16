import Zodiac.Amend.Statements

namespace Zodiac.Amend

open Rotation Runs Counting Window Inverse Terms Projection
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 58000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

theorem keyRule {both : Bool} :
    admits pad extend both (z13.map k) ↔ rule pad extend both (signs.map k) := by
  rw [criterion]
  constructor
  · rintro ⟨l,r,h⟩
    rwa [← agrees h]
  exact fun h => ⟨k,h,rfl⟩

theorem active (s : simultaneous pad extend (z13.map k) y) : base pad extend k := by
  obtain ⟨l,w,rfl,f,g⟩ := s
  have b : basic pad extend (signs.map k) := (agrees w.2.2.2) ▸ needed w w f g
  have first : (signs.map k).take 1 ⊆ long := (agrees w.2.2.2) ▸ (pins w f g).1
  exact ⟨b,first (.head _)⟩

theorem availableD (s : simultaneous pad extend (z13.map k) y)
    (p : position y angle r) : openD extend k := by
  obtain ⟨l,w,rfl,f,g⟩ := s
  obtain ⟨c,hc,eq⟩ := interior ⟨l,w,rfl,f,g⟩ p
  unfold openD
  rw [← agrees w.2.2.2]
  exact leaveD w f hc eq

theorem withoutBoth (s : simultaneous pad extend (z13.map k) y)
    (p : position y distance t) : changedD k := by
  obtain ⟨nh,nc⟩ := excludes _ _ _ _ _ s p
  have sub : signs.map k ⊆ z13.map k := List.map_subset k (by decide +kernel)
  exact ⟨fun h => nc (sub h),fun h => nh (sub h)⟩

theorem cleared (h : base pad extend k) (v : changedD k) :
    rule pad extend false (signs.map k) :=
  ⟨h.1,by change [k 'A'] ⊆ long;simpa using h.2,v.1,v.2,by simp⟩

theorem exactIff :
    admits pad extend true (z13.map k) ↔ base pad extend k ∧ changedD k ∧ openD extend k := by
  rw [keyRule]
  constructor
  · intro h
    exact ⟨⟨h.1,h.2.1 (.head _)⟩,⟨h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2 rfl⟩
  rintro ⟨h,v,d⟩
  exact ⟨h.1,(cleared h v).2.1,v.1,v.2,fun _ => d⟩

theorem alignedD (k : Key Char) (extend : Bool) (b : Char) :
    ∃ r, position (reading k extend false b) (angle.set 2 'E') r ∧
      apart (angle.set 2 'E') distance r 11 := by
  by_cases a : k 'A' = 'S'
  · refine ⟨19,⟨by decide +kernel,?_⟩,by decide +kernel⟩
    unfold reading
    rw [a]
    rfl
  refine ⟨17,⟨by decide +kernel,?_⟩,by decide +kernel⟩
  simp [reading,line,afterUnit,a]
  rfl

theorem singleD : SingleD := by
  intro pad extend k
  constructor
  · rintro ⟨_,_,_,_,y,_,t,s,_,p,_⟩
    exact ⟨active s,withoutBoth s p⟩
  rintro ⟨base,v⟩
  have h := cleared base v
  obtain ⟨b,m,outside⟩ := Projection.spare h.1.1
  obtain ⟨alpha,limit⟩ := allocated h m outside
  obtain ⟨short,start,emit,read⟩ := sharedLine k extend false b
  obtain ⟨one,two⟩ := cyclic h m
  have clean : simple (build k extend false b) := simpleOf (by rw [short];exact h.1.2.1)
  obtain ⟨r,atR,non⟩ := alignedD k extend b
  refine ⟨by decide +kernel,'E',by decide +kernel,by decide +kernel,_,r,11,
    ⟨_,⟨alpha,clean,makesRun start,emit⟩,read,?_⟩,atR,(uses k extend false b).1,non⟩
  apply (fitsBoth clean pad).mpr
  rw [read]
  exact ⟨one,two,limit⟩

end Zodiac.Amend
