import Zodiac.Typos.Statements

namespace Zodiac.Typos

inductive Cell where
  | first
  | second
  | fixed (c : Char)

open Cell

def fill (a b : Char) : Cell → Char
  | first => a
  | second => b
  | fixed c => c

def one (e : Edit) := act (source.map fixed) first e

def two (e f : Edit) := act (one e) second f

theorem mapAct {α β : Type} (k : α → β) (v : List α) (a : α) (e : Edit) :
    (act v a e).map k = act (v.map k) (k a) e := by
  cases e <;> simp [act,List.map_set,List.map_take,List.map_drop,List.map_reverse]

theorem render (a b : Char) (e : Edit) : (one e).map (fill a b) = act source a e := by
  rw [one,mapAct,List.map_map]
  rfl

theorem renderTwice (a b : Char) (e f : Edit) :
    (two e f).map (fill a b) = act (act source a e) b f := by
  rw [two,mapAct,render]
  rfl

def consistent (u v : Option Cell) : Bool :=
  match u,v with
  | some (fixed c), some (fixed d) => c == d
  | _,_ => true

theorem agree {a b : Char} {u v : Option Cell}
    (h : u.map (fill a b) = v.map (fill a b)) : consistent u v := by
  cases u with
  | none => rfl
  | some x =>
    cases x with
    | first | second => rfl
    | fixed c =>
      cases v with
      | none => rfl
      | some y => cases y <;> simp_all [consistent,fill]

def pairs := [(0,11),(4,8),(6,8),(4,6),(2,10),(7,12)]

def possible (vs : List Cell) : Bool :=
  vs.length == 13 && pairs.all fun (i,j) => consistent vs[i]? vs[j]?

theorem necessary {vs : List Cell} {k : Key Char} {a b : Char}
    (h : vs.map (fill a b) = z13.map k) : possible vs := by
  apply Bool.and_eq_true_iff.mpr
  have size := congrArg List.length h
  rw [List.length_map,List.length_map] at size
  refine ⟨beq_iff_eq.mpr (size.trans rfl),List.all_eq_true.mpr ?_⟩
  have ok : ∀ p ∈ pairs, z13[p.1]? = z13[p.2]? := by decide +kernel
  rintro ⟨i,j⟩ hpair
  apply agree (a:=a) (b:=b)
  rw [← List.getElem?_map,← List.getElem?_map,h,List.getElem?_map,List.getElem?_map,ok _ hpair]

def Across : Prop :=
  ∀ e ∈ edits source.length, ∀ f ∈ edits (one e).length, possible (two e f) = true → (e,f) ∈ paths

set_option maxHeartbeats 4000000 in
theorem across : Across := by
  unfold Across
  decide +kernel

theorem necessaryPaths : Paths := by
  rintro k e f ⟨m,a,b,p,h⟩
  apply across e m f
  · rw [← render a b,List.length_map] at p
    exact p
  exact necessary ((renderTwice a b e f).trans h)

end Zodiac.Typos
