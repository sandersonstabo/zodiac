import Zodiac.Appearances.Pascal

namespace Zodiac.Appearances

def sumOver {α : Type} (xs : List α) (f : α → Int) := (xs.map f).sum

def value (xs : List Nat) (f : Nat → Int) := sumOver (picks xs) fun u => f u.length

theorem combine {α : Type} (xs : List α) (f g : α → Int) :
    sumOver xs f + sumOver xs g = sumOver xs (fun x => f x + g x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumOver,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem next (x : Nat) (xs : List Nat) (f : Nat → Int) :
    value (x :: xs) f = value xs (fun n => f n + f (n+1)) := by
  simp only [value,sumOver,picks,List.map_append,List.map_map,List.sum_append,Function.comp_def,
    List.length_cons]
  exact combine (picks xs) (fun u => f u.length) (fun u => f (u.length+1))

theorem blank (xs : List Nat) : value xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rwa [next]

theorem individual (xs : List Nat) (t : Nat) :
    value xs (weight t) = if xs.length = t then 1 else 0 := by
  induction xs generalizing t with
  | nil => cases t <;> simp [value,sumOver,picks,weight,binom]
  | cons x xs ih =>
    rw [next]
    cases t with
    | zero => simp only [signedZero,blank]; simp
    | succ t =>
      simp only [signedStep]
      simpa using ih t

def empty (n : Nat) : Int := if n = 0 then 1 else 0

theorem indicator (xs : List Nat) : value xs empty = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [next]
    simp [empty]
    exact ih

theorem positive (xs : List Nat) : value xs nonempty = if 0 < xs.length then 1 else 0 := by
  have pair (t : Nat) : nonempty t + weight 0 t = empty t := by
    cases t with
    | zero => rfl
    | succ t => by_cases h : (t+1)%2 = 0 <;> simp [nonempty,weight,binom,empty,h]
  have both : value xs nonempty + value xs (weight 0) = value xs empty := by
    unfold value
    rw [combine]
    simp only [pair]
  rw [individual,indicator] at both
  split at both <;> split <;> omega

end Zodiac.Appearances
