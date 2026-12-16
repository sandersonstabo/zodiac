import Zodiac.Correction.Decision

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

def pairs : List (Char × Char) :=
  [('N','k'),('0','k'),('k','V'),('N','V'),('0','V'),('N','j'),('0','j'),('9','|')]

def broken (v w : Word) :=
  v.map (value v w) != w || pairs.any fun q =>
    value v w q.1 == value v w q.2 && decide (forbiddenBoth v q.1 q.2)

def existing (u w : Word) (i : Nat) (s : String) :=
  ∀ b ∈ z13 ++ z32, b ∈ s.toList ∨ broken (u.set i b) w = true

instance (u w : Word) (i : Nat) (s : String) : Decidable (existing u w i s) := by
  unfold existing; infer_instance

theorem known :
    existing Survivor.tape seventyTwo 5 "VK" ∧
    existing Survivor.tape seventyTwo 13 "jK" ∧
    existing Survivor.tape seventyFour 5 "VK" ∧
    existing Survivor.tape seventyFour 13 "N0K" ∧
    ∀ u ∈ alternatives, existing u ninety 13 "|" := by
  decide +kernel

theorem used (m : x ∈ Survivor.readings) (h : joint x v k) : broken v (v.map k) ≠ true := by
  intro b
  simp only [broken,Bool.or_eq_true,bne_iff_ne,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq] at b
  rcases b with b|⟨⟨a,c⟩,_,t,f⟩
  · exact b (List.map_congr_left (fun _ n => read n k))
  have g := f _ m
  apply impossible h g
  rw [read g.1 k,read g.2.1 k] at t
  exact t

theorem namedOnly (m : x ∈ Survivor.readings) (h : joint x v k)
    (e : existing u (v.map k) i s) (d : v = u.set i b) : named s b := by
  by_cases r : b ∈ z13 ++ z32
  · apply Or.inl
    apply (e _ r).resolve_right
    rw [← d]
    exact used m h
  exact .inr r

def pivot (u : Word) := repair u .replace 13

theorem vertical : ∀ u ∈ alternatives, forbiddenBoth (pivot u) '9' '|' ∧
    value (pivot u) ninety '9' = value (pivot u) ninety '|' := by
  decide +kernel

theorem narrowed (m : x ∈ Survivor.readings) (h : joint x v k) (d : u ∈ alternatives)
    (r : v = fill (repair u .replace 13) b) (e : v.map k = ninety) :
    b = '9' ∨ b = '|' := by
  obtain ⟨f,a⟩ := vertical _ d
  have g := f _ m
  rw [r] at h e
  by_cases t : b ∈ ['9','|']
  · simpa using t
  have y := retainKept (v:=pivot u) (by decide +kernel : ' ' ∉ ['9','|']) (Or.inr t)
  have p : '9' ≠ ' ' := by decide
  have q : '|' ≠ ' ' := by decide
  refine False.elim (impossible h ⟨keep g.1 p,keep g.2.1 q,g.2.2.1,?_⟩ ?_)
  · rw [show repair u .replace 13 = pivot u from rfl,y]
    exact g.2.2.2
  rw [← identifier e g.1 p,← identifier e g.2.1 q]
  exact a

theorem patched {u : Word} (c : clean u) (n : i < u.length) :
    fill (repair u .replace i) b = u.set i b := by
  induction u generalizing i with
  | nil => simp at n
  | cons a u ih =>
    simp only [clean,List.mem_cons,not_or] at c
    cases i with
    | zero =>
      change b::fill u b = b::u
      rw [Forward.literal c.2]
    | succ i =>
      change change b a::fill (repair u .replace i) b = a::u.set i b
      rw [ih c.2 (by simpa using n)]
      simp [change,Ne.symm c.1]

theorem necessaryWhen (a : Audited) : Necessary := by
  intro i j l n x m k v h
  obtain ⟨act,r,b,g,q⟩ := casesOnly a l n m h
  have u := h.2.2
  generalize Flips.projected i j = t at *
  rcases q with ⟨rfl,⟨w,rfl,rfl⟩|⟨w,rfl,p⟩⟩|⟨d,w,rfl,rfl⟩
  · refine .inl ⟨rfl,.inl ⟨w,g.trans ?_⟩⟩
    change fill (Survivor.tape.eraseIdx 13) b = _
    exact Forward.literal (by unfold clean;decide +kernel) _
  · have c : clean Survivor.tape := by unfold clean;decide +kernel
    have e : r < Survivor.tape.length := by rcases p with rfl|rfl <;> decide +kernel
    have y := g.trans (patched c e)
    rcases w with w|w <;> rcases p with rfl|rfl
    · exact .inl ⟨rfl,.inr (.inl ⟨w,.inl ⟨b,namedOnly m u (w.symm ▸ known.1) y,y⟩⟩)⟩
    · exact .inl ⟨rfl,.inr (.inl ⟨w,.inr ⟨b,namedOnly m u (w.symm ▸ known.2.1) y,y⟩⟩)⟩
    · exact .inl ⟨rfl,.inr (.inr ⟨w,.inl ⟨b,namedOnly m u (w.symm ▸ known.2.2.1) y,y⟩⟩)⟩
    exact .inl ⟨rfl,.inr (.inr ⟨w,.inr ⟨b,namedOnly m u (w.symm ▸ known.2.2.2.1) y,y⟩⟩)⟩
  · have cleanEnough : ∀ u ∈ alternatives, clean u ∧ 13 < u.length := by unfold clean; decide +kernel
    obtain ⟨f,t⟩ := cleanEnough _ d
    have y := g.trans (patched f t)
    refine .inr ⟨d,w,?_⟩
    rcases narrowed m u d g w with rfl|rfl
    · have other : named "|" '9' := namedOnly m u (w.symm ▸ known.2.2.2.2 _ d) y
      exact False.elim ((by unfold named unknown;decide +kernel : ¬named "|" '9') other)
    exact y

end Zodiac.Correction
