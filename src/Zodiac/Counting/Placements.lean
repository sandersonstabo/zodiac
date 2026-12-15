import Zodiac.Counting.Inventory
import Zodiac.Counting.Numbers

namespace Zodiac.Counting

open Misprint Completion Rotation

def Accept (stock : Bool) (p : Placement) (g : Key Char) :=
  Test p g ∧ Capitals p g ∧ (stock = true → Stock p g)

def Match (stock : Bool) (p : Placement) (e : Extra) :=
  Draw (printed p) (fun g => Accept stock p g ∧ Supply g p e)

variable {stock : Bool} {p q : Placement} {g k : Key Char} {w : Word} {e : Extra}

theorem possibleOf (h : p ∈ survivors) : possible p :=
  of_decide_eq_true (List.mem_filter.mp h).2

theorem matchTrue : Match true p e w ↔ Local p e w := by
  simp only [Match,Local,Draw,Standard,Accept,capsIff]
  constructor
  · rintro ⟨g,⟨⟨test,caps,need⟩,s⟩,rfl⟩
    exact ⟨g,⟨⟨test,s,caps⟩,need trivial⟩,rfl⟩
  · rintro ⟨g,⟨⟨test,s,caps⟩,need⟩,rfl⟩
    exact ⟨g,⟨⟨test,caps,fun _ => need⟩,s⟩,rfl⟩

theorem matchFalse : Match false p e w ↔ Basis p e upper w := by
  simp only [Match,Basis,Draw,Standard,Accept,capsIff]
  constructor
  · rintro ⟨g,⟨⟨test,caps,_⟩,s⟩,rfl⟩
    exact ⟨g,⟨test,s,caps⟩,rfl⟩
  · rintro ⟨g,⟨test,s,caps⟩,rfl⟩
    exact ⟨g,⟨⟨test,caps,by simp⟩,s⟩,rfl⟩

theorem matchSize (h : (p,e) ∈ trials) (stock : Bool) :
    Size (Match stock p e) (number stock p e) := by
  cases stock
  · exact (basisCount h).transport (fun _ => matchFalse.symm)
  · exact (limitedCount h).transport (fun _ => matchTrue.symm)

theorem acceptChange (a : Accept stock p g) (sec : p.2 = q.2) (fits : Supply g p (words q)) :
    Accept stock q g := by
  have same : clean q = clean p := by unfold clean;rw [sec]
  obtain ⟨t,cap,keep⟩ := a
  have stream : Stream q g = Stream p g := by unfold Completion.Stream;rw [same]
  refine ⟨⟨?_,t.anchorA,t.anchorN,t.anchorU,t.anchorR,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [same]
    exact fits
  · rw [← sec]
    exact t.anchorL
  · rw [same,← sec]
    exact t.only
  · rw [stream]
    exact t.follows
  · rw [stream]
    exact t.d
  · rw [stream,← sec]
    exact t.l
  · rw [stream]
    exact t.either
  · unfold Capitals
    rw [same]
    exact cap
  · unfold Stock Reserve
    rw [stream,← sec]
    exact keep

theorem agreed (same : (printed p).map g = (printed q).map k) (i : Nat) (hi : i ∈ long) :
    g (clean p i) = k (clean q i) := by
  simp only [printed,List.map_map,List.map_inj_left] at same
  exact same i hi

theorem overlapIff (hq : possible q) (sec : p.2 = q.2) :
    Match stock p (words q) w ↔ Match stock p [] w ∧ Match stock q [] w := by
  constructor
  · rintro ⟨g,⟨a,extra⟩,rfl⟩
    refine ⟨⟨g,⟨a,by simp [Supply]⟩,rfl⟩,
      ⟨g,⟨acceptChange a sec extra,by simp [Supply]⟩,?_⟩⟩
    unfold printed clean
    rw [sec]
  · rintro ⟨⟨g,⟨a,_⟩,rfl⟩,k,⟨b,_⟩,eq⟩
    refine ⟨g,⟨a,?_⟩,rfl⟩
    intro t ht
    have inside : t.1 ∈ long := inBounds (permitted hq) t ((spell _).symm ▸ ht)
    exact (agreed eq.symm t.1 inside).trans (b.1.words t ht)

end Zodiac.Counting
