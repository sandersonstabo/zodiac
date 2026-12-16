import Zodiac.Only.Letters

namespace Zodiac.Only

open Rotation Partial Covering Turns

theorem comparison (w : Schedule) (a : Char) (s : Word) : breaks w a s ≤ skips w a s := by
  unfold breaks skips
  generalize gaps _ _ = values
  induction values with
  | nil => simp
  | cons v t ih =>
    rw [List.filter_cons,List.sum_cons]
    split
    next h =>
      simp only [decide_eq_true_eq,List.length_cons] at h ⊢
      omega
    omega

theorem addGap (w : Schedule) (less : breaks w 'N' z13 < skips w 'N' z13) :
    both breaks w < both skips w := by
  have bound (xs : Word) :
      (xs.map fun a => breaks w a z13 + breaks w a z32).sum + (if 'N' ∈ xs then 1 else 0) ≤
      (xs.map fun a => skips w a z13 + skips w a z32).sum := by
    induction xs with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons,List.sum_cons]
      have u := comparison w a z13
      have v := comparison w a z32
      by_cases h : a = 'N'
      · subst a
        simp only [List.mem_cons,true_or,ite_true]
        omega
      have h' : 'N' ≠ a := Ne.symm h
      simp only [List.mem_cons,h',false_or]
      omega
  have inList : 'N' ∈ alphabet := by decide +kernel
  have n := bound alphabet
  rw [ite_eq_left inList] at n
  exact n

theorem tight : Tight := by
  intro w p h
  obtain ⟨a,r⟩ := choices h
  have limit := (configs p.1 a).1
  rw [←r] at limit
  unfold sizes at limit
  obtain ⟨i,n,m,o⟩ := limit
  have hI := (small h (by decide +kernel : 'I' ∈ limited)).1.trans i
  have hN := (small h (by decide +kernel : 'N' ∈ limited)).1.trans n
  have hM := (small h (by decide +kernel : 'M' ∈ limited)).1.trans m
  have hO := (small h (by decide +kernel : 'O' ∈ limited)).1.trans o
  obtain ⟨_,_,_,_,si,sn,ss⟩ := caps h
  obtain ⟨alt,_,_,_,total,b⟩ := forced p w h.1 h.2
  have less : breaks w 'N' z13 < skips w 'N' z13 := by
    obtain ⟨aa,ee,nn,zz,oo,tt,mm,yy⟩ := keys alt
    have printed : z13 = ['A','E','N','z','0','K','0','M','0','[','N','A','M'] := by decide +kernel
    have shape : project w.key 'N' z13 = ['z','M','M'] := by simp [project,printed,aa,ee,nn,zz,oo,tt,mm,yy]
    rw [sn,breaks,shape]
    have backM := back (wheel w 'N') 'M'
    rw [skips,shape] at sn
    simp only [gaps,List.sum_cons,List.sum_nil] at sn
    have zero : jump (wheel w 'N') 'z' 'M' = 0 := by omega
    have two : jump (wheel w 'N') 'M' 'M' = 2 := by omega
    simp [gaps,zero,two]
  have smallB := addGap w less
  exact ⟨hI,hN,hM,hO,si,sn,ss,by omega⟩

end Zodiac.Only
