import Zodiac.Alternation.Statements

namespace Zodiac.Alternation

open Rotation

variable {w x y z : Word} {a b : Char}

theorem firstReturn (x y : Word) (nd : x.Nodup) :
    (x ++ y).Nodup ∨ ∃ (u v : Word) (a : Char), x ++ y = u ++ a :: v ∧ u.Nodup ∧ a ∈ u := by
  induction y generalizing x with
  | nil => exact .inl (by simpa using nd)
  | cons c t ih =>
    by_cases seen : c ∈ x
    · exact .inr ⟨x,t,c,rfl,nd,seen⟩
    have step : (x ++ [c]).Nodup := by
      refine List.nodup_append.mpr ⟨nd,by simp,?_⟩
      intro d hd e he
      simp at he
      subst e
      exact fun eq => seen (eq ▸ hd)
    simpa using ih (x ++ [c]) step

theorem between (h : Spans (x ++ a :: y ++ a :: z)) :
    x ++ a :: y ++ a :: z ⊆ a :: y := by
  apply h
  exact ⟨x,z,by simp [List.append_assoc]⟩

theorem start (h : Spans (x ++ a :: y)) (nd : x.Nodup) (seen : a ∈ x) :
    ∃ t : Word, x = a :: t ∧ (x ++ a :: y) ⊆ x := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp seen
  have sub := between (x := l) (y := r) (z := y) (a := a)
    (by simpa [List.append_assoc] using h)
  cases l with
  | nil => exact ⟨r,rfl,sub⟩
  | cons b s =>
    have mem := sub (List.mem_append_left (a :: y) (List.mem_append_left (a :: r)
      (show b ∈ b :: s by simp)))
    exact False.elim ((List.nodup_append.mp nd).2.2 b (by simp) b mem rfl)

theorem cover (h : Spans w) : ∃ c : Word, c.Nodup ∧ w ⊆ c ∧ List.IsPrefix c w := by
  rcases firstReturn [] w (by simp) with hn|⟨u,v,b,eq,nd,hb⟩
  · exact ⟨w,hn,List.Subset.refl _,List.prefix_refl _⟩
  · change w = u ++ b :: v at eq
    subst w
    exact ⟨u,nd,(start h nd hb).choose_spec.2,List.prefix_append _ _⟩

theorem spansTail (h : Spans (a :: w)) : Spans w := by
  intro c gap sub d hd
  have part : List.IsInfix w (a :: w) := ⟨[a],[],by simp⟩
  exact h c gap (sub.trans part) (List.mem_cons_of_mem _ hd)

theorem rotate (a : Char) (x : Word) (n : Nat) :
    a :: copies (x ++ [a]) n = copies (a :: x) n ++ [a] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change a :: copies (x ++ [a]) (n+1) = copies (a :: x) (n+1) ++ [a]
    have split (u : Word) : copies u (n+1) = u ++ copies u n := by
      simp [copies,List.replicate_succ]
    rw [split,split,List.append_assoc x,List.cons_append,List.nil_append,ih]
    simp

theorem followsPrefix (h : Spans w) (nd : x.Nodup) (sub : w ⊆ x) (first : List.IsPrefix x w) :
    ∃ n, List.IsPrefix w (copies x n) := by
  induction w generalizing x with
  | nil => exact ⟨0,List.nil_prefix⟩
  | cons a t ih =>
    obtain ⟨tail,eq⟩ := first
    have head : a ∈ x := sub (by simp)
    cases x with
    | nil => contradiction
    | cons c rest =>
      simp only [List.cons_append,List.cons.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      cases tail with
      | nil => exact ⟨1,by simp [copies]⟩
      | cons d w =>
        have seen : d ∈ c :: rest := sub (by simp)
        have h' : Spans ((c :: rest) ++ d :: w) := h
        obtain ⟨r,he,_⟩ := start h' nd seen
        simp only [List.cons.injEq] at he
        obtain ⟨rfl,rfl⟩ := he
        have nr : (rest ++ [c]).Nodup := by
          obtain ⟨no,un⟩ := List.nodup_cons.mp nd
          exact List.nodup_append.mpr ⟨un,by simp,fun b hb e he => by
            simp at he
            subst e
            exact fun eq => no (eq ▸ hb)⟩
        have suff : rest ++ c :: w ⊆ rest ++ [c] := by
          intro e he
          have hm := sub (List.mem_cons_of_mem _ he)
          simpa [or_comm] using hm
        have pre : List.IsPrefix (rest ++ [c]) (rest ++ c :: w) := ⟨w,by simp⟩
        obtain ⟨n,v,ev⟩ := ih (spansTail h) nr suff pre
        refine ⟨n+1,v ++ rest,?_⟩
        rw [← List.append_assoc,List.cons_append,ev,rotate,List.append_assoc]
        have last : copies (c :: rest) (n+1) = copies (c :: rest) n ++ (c :: rest) := by
          simp [copies,List.replicate_succ']
        simpa using last.symm

end Zodiac.Alternation
