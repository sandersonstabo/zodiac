import Zodiac.Intervals.Width
import Zodiac.Alignment.Blocks

namespace Zodiac.Intervals

open Counting Alignment Precedence

def band (lo hi : Nat) := List.range' lo (hi-lo)

theorem distinct (i j : Nat) : (band i j).Nodup := List.nodup_range' 1

theorem between {x lo hi : Nat} : x ∈ band lo hi ↔ lo ≤ x ∧ x < hi := by
  simp only [band,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨i,_,rfl⟩
    omega
  rintro ⟨_,_⟩
  exact ⟨x-lo,by omega,by omega⟩

def boxes (n : Nat) :=
  (List.range 2).flatMap fun a =>
  (band (a+n-2) n).flatMap fun f =>
  (band (a+1) (f-3)).flatMap fun b =>
  (band (b+3) f).map fun e => Outer.mk a b e f

theorem inBoxes {n : Nat} {q : Outer} : q ∈ boxes n ↔ frame n q := by
  rcases q with ⟨a,b,e,f⟩
  simp only [boxes,List.mem_flatMap,List.mem_map,between,List.mem_range,Outer.mk.injEq,frame]
  constructor
  · rintro ⟨_,_,_,⟨_,_⟩,_,⟨_,_⟩,_,⟨_,_⟩,rfl,rfl,rfl,rfl⟩
    omega
  rintro ⟨_,_,_,_,_⟩
  exact ⟨a,by omega,f,by omega,b,by omega,e,by omega,rfl,rfl,rfl,rfl⟩

theorem boxesNd (n : Nat) : (boxes n).Nodup := by
  unfold boxes
  apply uniqueUnion List.nodup_range
  · intro a
    apply uniqueUnion (distinct _ _)
    · intro f
      apply uniqueUnion (distinct _ _)
      · intro b
        exact uniqueImage (distinct _ _) (by simp)
      intro i j p h g
      rcases p with ⟨u,v,w,x⟩
      simp only [List.mem_map,Outer.mk.injEq] at h g
      grind
    intro i j p h g
    rcases p with ⟨u,v,w,x⟩
    simp only [List.mem_flatMap,List.mem_map,Outer.mk.injEq] at h g
    grind
  intro i j p h g
  rcases p with ⟨u,v,w,x⟩
  simp only [List.mem_flatMap,List.mem_map,Outer.mk.injEq] at h g
  grind

def orders : List Order := [.xyz,.xzy,.yxz,.yzx,.zxy,.zyx]

def options (n : Nat) (q : Outer) (keep : Order → Bool) :=
  orders.filter fun o => far n q o && keep o

theorem inOptions {q : Outer} {n : Nat} {o : Order} {keep : Order → Bool} :
    o ∈ options n q keep ↔ far n q o = true ∧ keep o = true := by
  have all : o ∈ orders := by cases o <;> decide
  simp [options,all]

theorem optionsNd (n : Nat) (q : Outer) (keep : Order → Bool) :
    (options n q keep).Nodup := by
  have h : orders.Nodup := by decide +kernel
  exact h.filter _

end Zodiac.Intervals
