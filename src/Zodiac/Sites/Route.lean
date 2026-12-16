import Zodiac.Sites.Transfer

namespace Zodiac.Sites

open Rotation Catalog Clues Covering Partial

abbrev Target := Nat × Spot

def substitute (p : Spot) : Target :=
  if p.2 = 7 then (7,15,7)
  else if p.2 = 8 then (5,15,8)
  else if p.1 = 21 ∨ p.1 = 23 then (12,p.1,15)
  else if p.1 = 10 then (if p.2 = 24 ∨ p.2 = 26 then 10 else 9,10,17)
  else if p.2 = 24 ∨ p.2 = 26 then (10,17,11)
  else (9,18,12)

def deletion (p : Spot) : Target :=
  if p.2 = 7 then (7,15,8)
  else if p.2 = 8 then (5,15,8)
  else if p.2 = 26 then (0,15,26)
  else if p.1 = 10 then (if p.2 = 24 then 10 else 9,10,17)
  else if p.2 = 4 then (10,p.1,4)
  else if p.2 = 24 then (10,17,12)
  else (10,15,p.2)

def recover (op : Edit) : Spot → Target :=
  match op with
  | .replace => substitute
  | .omit => deletion

def valid (op : Edit) (site : Nat) (x : Target) :=
  x.1 != site && x.1 < 13 && (places op x.1).contains x.2 && decide (Given (demands op x.1 x.2))

def checked (op : Edit) (site : Nat) (v : Char) (p : Spot) (x : Target) :=
  let m := demands op site p
  !viable m || clear m v || (valid op site x && carries m (demands op x.1 x.2) v)

def Tested (op : Edit) (site : Nat) (v : Char) (f : Spot → Target) :=
  (places op site).all fun p => checked op site v p (f p)

theorem needed {op : Edit} {site : Nat} {v : Char} {f : Spot → Target}
    (pass : Tested op site v f) (k : Key Char) (h : Required k op site) :
    v ∈ "AN0M".toList.map k := by
  by_cases hv : v ∈ "AN0M".toList.map k
  · exact hv
  obtain ⟨⟨p,hp,j,eq,ok,good,upper⟩,no,unique⟩ := h
  have sound := original eq good upper
  have support := linked eq good (bounded op site p) ok
  have test := List.all_eq_true.mp pass p hp
  simp only [checked,usable support ok,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,valid,bne_iff_ne,List.contains_iff_mem,decide_eq_true_eq] at test
  rcases test with clearAt|⟨⟨⟨⟨ne,bound⟩,mem⟩,given⟩,move⟩
  · obtain ⟨q,_,hq,works⟩ := placeQuiet sound (outOfRange support clearAt hv)
    exact (no ⟨q,complete.2.2.2.1 hq,works⟩).elim
  exact (ne (unique _ bound ⟨_,mem,realize given sound (transfer support hv move)⟩)).elim

end Zodiac.Sites
