import Zodiac.Ends.Separate

namespace Zodiac.Ends

open Rotation

def restFive (x : Word) := [2,5,7,9,10].map (fun i => x.getD i ' ')

def filled : Word → Word
  | [a,b,c,d,e] => ['A','E',a,'z','0',b,'0',c,'0',d,e,'A','M']
  | _ => []

def pieces : List Word := ((inserts '[' ['N','N']).flatMap (inserts 'M')).flatMap (inserts 'K')

theorem loose (x : Word) (h : x.Perm ['K','M','[','N','N']) : x ∈ pieces := by
  have a : 'K' ∈ x := h.mem_iff.mpr (by decide +kernel)
  have rest : (x.erase 'K').Perm ['M','[','N','N'] := h.erase 'K'
  have b : 'M' ∈ x.erase 'K' := rest.mem_iff.mpr (by decide +kernel)
  have last : ((x.erase 'K').erase 'M').Perm ['[','N','N'] := rest.erase 'M'
  have c : '[' ∈ (x.erase 'K').erase 'M' := last.mem_iff.mpr (by decide +kernel)
  have eq : (((x.erase 'K').erase 'M').erase '[') = ['N','N'] :=
    List.perm_replicate.mp (show List.Perm _ (List.replicate 2 'N') from last.erase '[')
  have inside := reinsert '[' _ c
  rw [eq] at inside
  exact List.mem_flatMap.mpr ⟨_,List.mem_flatMap.mpr ⟨_,inside,reinsert 'M' _ b⟩,reinsert 'K' _ a⟩

theorem countFilled (s : Word) (h : s.length = 5) (a : Char) :
    (filled s).count a = s.count a + ['A','E','z','0','0','0','A','M'].count a := by
  cases s with | nil => simp at h | cons b s =>
  cases s with | nil => simp at h | cons c s =>
  cases s with | nil => simp at h | cons d s =>
  cases s with | nil => simp at h | cons e s =>
  cases s with | nil => simp at h | cons f s =>
  have hs : s = [] := List.length_eq_zero_iff.mp (by simpa using h)
  subst s
  simp only [filled,List.count_cons,List.count_nil]
  omega

theorem pieceOrder {s : Word} (h : s.length = 5) (e : (filled s).Perm z13) : s ∈ pieces := by
  apply loose
  rw [List.perm_iff_count]
  intro a
  have p := e.count_eq a
  have eq : (filled ['N','K','M','[','N']).Perm z13 := by decide +kernel
  have t : (['N','K','M','[','N'] : Word).Perm ['K','M','[','N','N'] := by decide +kernel
  have right := eq.count_eq a
  rw [countFilled s h] at p
  rw [countFilled _ rfl,t.count_eq] at right
  omega

theorem placeFive {x : Word} (len : x.length = 13) (result : firstLast x)
    (z : x.getD 3 ' ' = 'z') (zeros : centered x) : filled (restFive x) = x := by
  obtain ⟨openX,endX⟩ := result
  obtain ⟨u,v,w⟩ := zeros
  cases x with | nil => simp at len | cons a x =>
  cases x with | nil => simp at len | cons b x =>
  cases x with | nil => simp at len | cons c x =>
  cases x with | nil => simp at len | cons d x =>
  cases x with | nil => simp at len | cons e x =>
  cases x with | nil => simp at len | cons f x =>
  cases x with | nil => simp at len | cons g x =>
  cases x with | nil => simp at len | cons h x =>
  cases x with | nil => simp at len | cons i x =>
  cases x with | nil => simp at len | cons j x =>
  cases x with | nil => simp at len | cons k x =>
  cases x with | nil => simp at len | cons l x =>
  cases x with | nil => simp at len | cons m x =>
  have empty : x = [] := List.length_eq_zero_iff.mp (by simpa using len)
  subst x
  change [a,b] = ['A','E'] at openX
  change [l,m] = ['A','M'] at endX
  change d = 'z' at z
  change e = '0' at u
  change g = '0' at v
  change i = '0' at w
  simp only [List.cons.injEq,and_true] at openX endX
  obtain ⟨rfl,rfl⟩ := openX
  obtain ⟨rfl,rfl⟩ := endX
  subst d
  subst e
  subst g
  subst i
  rfl

theorem fillGiven {x : Word} (hp : x.Perm z13) (even : parity x ['['])
    (zeros : centered x) (sep : separate x) (t : test x) :
    filled (restFive x) = x ∧ x.eraseDups.drop 6 = "M[".toList := by
  obtain ⟨short,full,r,hr,ok⟩ := t
  have rev : reverseTest x r := ⟨hp,sep,hr,ok,short⟩
  have len : x.length = 13 := hp.length_eq
  have result := (frame.2 _ _ rev).1
  have tail := (mismatch _ _ rev full).2.1
  obtain ⟨_,_,_,_,_,disj⟩ := rotation rev
  have z : x.getD 3 ' ' = 'z' := by
    refine disj.resolve_right ?_
    intro e
    have bad := even 10 (by rw [len]; decide +kernel) (by rw [e]; decide +kernel)
    contradiction
  exact ⟨placeFive len result z zeros,tail⟩

theorem fillEq {x : Word} (h : mask x) (t : test x) :
    filled (restFive x) = x ∧ x.eraseDups.drop 6 = "M[".toList :=
  fillGiven h.1 (paritySub h.2.1 (by decide +kernel)) h.2.2
    (separated _ h.1 t.1 (paritySub h.2.1 (by decide +kernel))) t

end Zodiac.Ends
