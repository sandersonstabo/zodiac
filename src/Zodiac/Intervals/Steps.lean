import Zodiac.Intervals.Frames
import Zodiac.Columns.Population

namespace Zodiac.Intervals

open Alignment Precedence Counting

def progressions :=
  (band 1 7).flatMap fun k => (List.range (13-2*k)).map (fun i => (i,k))

theorem progressionsNd : progressions.Nodup := by
  apply uniqueUnion (distinct _ _)
  · intro k
    exact uniqueImage List.nodup_range (by simp)
  intro i j p h g
  rcases p with ⟨a,b⟩
  simp only [List.mem_map,Prod.mk.injEq] at h g
  grind

theorem inProgressions {s t : Nat} : (s,t) ∈ progressions ↔ 0 < t ∧ s+2*t < 13 := by
  simp only [progressions,List.mem_flatMap,List.mem_map,Prod.mk.injEq,between,List.mem_range]
  constructor
  · rintro ⟨_,_,_,_,rfl,rfl⟩
    omega
  rintro ⟨_,_⟩
  exact ⟨t,by omega,s,by omega,rfl,rfl⟩

def centers (q : Outer) :=
  (band (q.b+1) (q.e-1)).flatMap fun c =>
    (band (c+1) q.e).map fun d => (c,d)

theorem centersNd (q : Outer) : (centers q).Nodup := by
  apply uniqueUnion (distinct _ _)
  · intro c
    exact uniqueImage (distinct _ _) (by simp)
  intro i j p h g
  rcases p with ⟨a,b⟩
  simp only [List.mem_map,Prod.mk.injEq] at h g
  grind

theorem inCenters {q : Outer} {c d : Nat} : (c,d) ∈ centers q ↔ middle q (c,d) := by
  simp only [centers,List.mem_flatMap,List.mem_map,Prod.mk.injEq,between,middle]
  constructor
  · rintro ⟨_,⟨_,_⟩,_,⟨_,_⟩,rfl,rfl⟩
    omega
  rintro ⟨_,_,_⟩
  exact ⟨c,by omega,d,by omega,rfl,rfl⟩

def compatible (q : Outer) (u : Location) (p : Location) : Bool :=
  let (c,d) := u
  let (x,k) := p
  let z := x+2*k
  let used := [q.a,q.b,c,d,q.e,q.f]
  decide (q.a+q.b+c+28 ≤ d+q.e+q.f+2*k) &&
    decide (x < d) && decide (c < z) &&
    !used.contains x && !used.contains (x+k) && !used.contains z

def usable (q : Outer) (u : Location) := progressions.filter (compatible q u)

theorem inUsable {q : Outer} {c d x k : Nat} :
    (x,k) ∈ usable q (c,d) ↔
    arithmetic q c d x k ∧ q.a+q.b+c+28 ≤ d+q.e+q.f+2*k := by
  rw [usable,List.mem_filter,inProgressions]
  simp [compatible,arithmetic]
  grind

def rows (keep : Order → Bool) (q : Outer) (u : Location) :=
  (options 13 q keep).length * (usable q u).length

def block (keep : Order → Bool) (q : Outer) :=
  ((centers q).map (rows keep q)).sum

def shortSum (keep : Order → Bool) := ((boxes 13).map (block keep)).sum

theorem countShort (keep : Order → Bool) :
    Size (fun s => shortTest s ∧ keep s.2.2.1 = true) (shortSum keep) := by
  let test := fun q u => fun t : Order × Location =>
    t.1 ∈ options 13 q keep ∧ t.2 ∈ usable q u
  have one (q : Outer) (u : Location) (_ : u ∈ centers q) :
      Size (test q u) (rows keep q u) := by
    have w : Size (fun o => o ∈ options 13 q keep) (options 13 q keep).length :=
      ⟨_,optionsNd _ _ _,rfl,fun _ => Iff.rfl⟩
    have k : Size (fun p => p ∈ usable q u) (usable q u).length :=
      ⟨_,progressionsNd.filter _,rfl,fun _ => Iff.rfl⟩
    exact w.prod k
  let each := fun q => fun t : Location × Order × Location =>
    t.1 ∈ centers q ∧ test q t.1 t.2
  have all (q : Outer) (_ : q ∈ boxes 13) : Size (each q) (block keep q) :=
    together (centersNd q) (test q) (rows keep q) (one q)
  apply (together (boxesNd 13) each (block keep) all).transport
  rintro ⟨q,⟨c,d⟩,w,x,k⟩
  simp only [each,test,inBoxes,inCenters,inOptions,inUsable,shortTest]
  constructor
  · rintro ⟨h,m,⟨f,yes⟩,a,b⟩
    obtain ⟨link,wide⟩ := (decompose q c d 13 w).mpr ⟨h,m,f⟩
    have eq := sumSpan link w
    exact ⟨⟨link,wide,a,by omega⟩,yes⟩
  rintro ⟨⟨link,wide,a,b⟩,yes⟩
  obtain ⟨h,m,f⟩ := (decompose q c d 13 w).mp ⟨link,wide⟩
  have eq := sumSpan link w
  exact ⟨h,m,⟨f,yes⟩,a,by omega⟩

end Zodiac.Intervals
