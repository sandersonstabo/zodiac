import Zodiac.Correction.Statements

namespace Zodiac.Correction

open Rotation Overlap Transfer
open Inverse (atPos)
open Forward (Near fill change clean edits)
open Local (menu joins text headText)
open Grammar (Expr)

set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

variable {w u v t x y z : Word} {a b c : Char} {k : Key Char} {i j n : Nat} {d : Bool}
variable {q r : Expr} {s : String} {p : Slot} {g : Record}
variable {act : Action} {b₀ : Char}

def matched (a : Action) (w y : Word) (i : Nat) : Prop :=
  match a with
  | .drop => Whole.extra w y i
  | .insert => Whole.missing w y i
  | .replace => Whole.stable w y i
  | .swap => Whole.swap w y i

def bound (a : Action) (n : Nat) : Nat :=
  match a with
  | .drop => n
  | .insert => n+1
  | .replace => n
  | .swap => n-1

theorem next (h : matched act w y i) (a : Char) :
    matched act (a::w) (a::y) (i+1) := by
  cases act <;> obtain ⟨e,r⟩ := h <;> refine ⟨by simp [e],?_⟩
  · rintro (_|j) hj
    · rfl
    rw [Whole.consAt,r j (by omega)]
    split
    · rw [ite_eq_left (by omega),Whole.consAt]
    rw [ite_eq_right (by omega),show j+1-1 = j-1+1 by omega,Whole.consAt]
  · rintro (_|j)
    · rfl
    rw [Whole.consAt,r]
    split
    · rw [ite_eq_left (by omega),Whole.consAt]
    rw [ite_eq_right (by omega),Whole.consAt]
  · rintro (_|j) hj
    · rfl
    rw [Whole.consAt,Whole.consAt,r j (by omega)]
  · rintro (_|j)
    · rfl
    rw [Whole.consAt,r]
    by_cases one : j = i
    · simp [one,Whole.consAt]
    by_cases two : j = i+1
    · simp [two,Whole.consAt]
    simp [one,two,Whole.consAt]

theorem align (h : Near u v) (c : clean u) (k : Key Char) :
    u = v ∨ ∃ a i b, i < bound a u.length ∧ v = fill (repair u a i) b ∧
    matched a (v.map k) (u.map k) i := by
  induction h with
  | done => exact .inl rfl
  | keep d h ih =>
    simp only [clean,List.mem_cons,not_or] at c
    rcases ih c.2 with rfl|⟨a,i,b,l,e,r⟩
    · exact .inl rfl
    refine .inr ⟨a,i+1,b,?_,?_,next r _⟩
    · cases a <;> simp only [bound,List.length_cons] at * <;> omega
    rw [e]
    simp [repair,fill,change,Ne.symm c.1]
  | replace a b t =>
    refine .inr ⟨.replace,0,b,by simp [bound],?_,rfl,?_⟩
    · change b::t = b::fill t b
      rw [Forward.literal (fun s => c (by simp [s]))]
    rintro (_|j) h
    · contradiction
    rfl
  | «omit» a t =>
    refine .inr ⟨.drop,0,' ',by simp [bound],?_,rfl,?_⟩
    · exact (Forward.literal (u:=t) (fun s => c (by simp [s])) _).symm
    rintro (_|j) h
    · contradiction
    rfl
  | add a t =>
    refine .inr ⟨.insert,0,a,by simp [bound],?_,rfl,fun _ => rfl⟩
    change a::t = a::fill t a
    rw [Forward.literal c]
  | reverse a b t =>
    refine .inr ⟨.swap,0,' ',by simp [bound],?_,rfl,?_⟩
    · change b::a::t = fill (b::a::t) ' '
      simp [fill,funext inert]
    rintro (_|(_|j)) <;> rfl

def sample (w : Word) (a : Action) (i : Nat) :=
  match a with
  | .drop => extra w i
  | .insert => missing w i
  | .replace => steady w i
  | .swap => Transfer.swap w i

theorem coding (m : matched act w y i) (h : i < bound act 32) (c : clean w) (l : y.length = 32) :
    ∃ b, y = fill (stamp (sample w act i)) b := by
  cases act <;> obtain ⟨t,m⟩ := m <;> simp only [bound] at h
  · refine ⟨atPos y i,expansion l ?_⟩
    intro j hj
    simp only [sample,extra]
    split
    · subst j; simp [change]
    · rename_i hji
      rw [m j hji,fixed c _ (by split <;> omega)]
  · refine ⟨' ',expansion l ?_⟩
    intro j _
    rw [inert]
    exact m j
  · refine ⟨atPos y i,expansion l ?_⟩
    intro j hj
    simp only [sample,steady]
    split
    · subst j; simp [change]
    · rename_i hji
      rw [m j hji,fixed c _ (by omega)]
  · refine ⟨' ',expansion l ?_⟩
    intro j _
    rw [inert,m j]
    simp only [sample,Transfer.swap]
    congr 1; split
    · rfl
    split <;> omega

end Zodiac.Correction
