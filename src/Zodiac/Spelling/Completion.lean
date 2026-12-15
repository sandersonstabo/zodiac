import Zodiac.Spelling.Statements

namespace Zodiac.Spelling

open Rotation Clues

theorem consistent {k : Key Char} {m : Mask} (h : Matches k m) : Coherent m := by
  intro p hp q hq eq
  exact (h p hp).symm.trans ((congrArg k eq).trans (h q hq))

theorem realizes {m : Mask} (h : Coherent m) : ∃ k : Key Char, Matches k m := by
  induction m with
  | nil => exact ⟨id,by simp [Matches]⟩
  | cons p t ih =>
    obtain ⟨k,ok⟩ := ih (fun x hx y hy => h x (by simp [hx]) y (by simp [hy]))
    refine ⟨fun c => if c = p.1 then p.2 else k c,?_⟩
    intro q hq
    dsimp only
    split
    · rename_i e
      exact h p (by simp) q hq e.symm
    rename_i ne
    rcases List.mem_cons.mp hq with rfl | ht
    · exact False.elim (ne rfl)
    exact ok q ht

theorem matched (k : Key Char) (x y : Word) (len : x.length = y.length) :
    x.map k = y ↔ Matches k (x.zip y) := by
  induction x generalizing y with
  | nil =>
    have eq : y = [] := by simpa using len.symm
    simp [eq,Matches]
  | cons a t ih =>
    cases y with
    | nil => simp at len
    | cons b v =>
      simp only [List.map_cons,List.cons.injEq,List.zip_cons_cons,ih v (by simpa using len)]
      simp [Matches]

theorem reference : Reference := by
  intro x y len
  constructor
  · rintro ⟨k,h⟩
    exact consistent ((matched k x y len).mp h)
  intro h
  obtain ⟨k,ok⟩ := realizes h
  exact ⟨k,(matched k x y len).mpr ok⟩

theorem add {m : Mask} {c : Char} {allowed : Char → Prop} :
    (∃ k : Key Char, Matches k m ∧ allowed (k c)) ↔ Coherent m ∧ Fill m c allowed := by
  constructor
  · rintro ⟨k,ok,h⟩
    exact ⟨consistent ok,_,h,fun a ha => (ok (c,a) ha).symm⟩
  rintro ⟨good,b,hb,copy⟩
  obtain ⟨k,old⟩ := realizes good
  refine ⟨fun i => if i = c then b else k i,?_,by simpa⟩
  rintro ⟨i,v⟩ hi
  by_cases e : i = c
  · subst i
    simpa using (copy v hi).symm
  simpa [e] using old (i,v) hi

theorem restoration : Restoration := by
  intro pre post x y c allowed l r
  have eq (k : Key Char) :
      (pre ++ c::post).map k = x ++ k c :: y ↔ Matches k ((pre ++ post).zip (x ++ y)) := by
    rw [← matched k _ _ (by simp [l,r]),List.map_append,List.map_append,List.map_cons]
    have lengths : (pre.map k).length = x.length := by simp [l]
    constructor
    · intro h
      obtain ⟨a,b⟩ := List.append_inj h lengths
      rw [a,(List.cons.inj b).2]
    intro h
    obtain ⟨a,b⟩ := List.append_inj h lengths
    rw [a,b]
  simp only [eq]
  exact add

theorem deletion : Deletion := by
  intro signs pre post discard len
  rw [List.eraseIdx_append,ite_eq_right (Nat.lt_irrefl _),Nat.sub_self]
  exact reference signs (pre ++ post) (by simpa)

end Zodiac.Spelling
