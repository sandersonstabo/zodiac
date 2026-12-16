import Zodiac.Window.Tone

namespace Zodiac.Window

open Rotation Runs Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {x v : Word}

variable {s : Tones} {t : Tone}

theorem bundle {α β : Type} {P : α → Prop} {n m : Nat} (base : Size P n) (B : α → β → Prop)
    (parts : ∀ x, P x → Size (B x) m)
    (apart : ∀ a, P a → ∀ b, P b → ∀ y, B a y → B b y → a = b) :
    Size (fun y => ∃ x, P x ∧ B x y) (n*m) := by
  obtain ⟨xs,nd,rfl,mem⟩ := base
  have h := Size.constant nd B (fun a ha => parts a ((mem a).mp ha))
    (fun a ha b hb => apart a ((mem a).mp ha) b ((mem b).mp hb))
  exact h.transport (fun y => by simp only [mem])

def weight (pad : Bool) : Tones → Nat
  | [] => 1
  | t :: s => weight pad s * (stock pad t - s.count t)

theorem weightCorrect (pad : Bool) (s : Tones) : Size (toneWord pad s) (weight pad s) := by
  induction s with
  | nil =>
    apply (Size.single ([] : Word)).transport
    intro v
    simp [toneWord]
    exact ⟨fun h => by cases h; simp,fun h => h.2.2⟩
  | cons t s ih =>
    let B := fun v x => ∃ a, (a ∈ useBoth pad ∧ tint pad a = t ∧ a ∉ v) ∧ a :: v = x
    have parts : ∀ v, toneWord pad s v → Size (B v) (stock pad t - s.count t) := by
      rintro v ⟨nd,sub,rfl⟩
      exact (leftSize t nd sub).image (fun a => a :: v)
        (fun a _ b _ eq => (List.cons.inj eq).1)
    have apart : ∀ a, toneWord pad s a → ∀ b, toneWord pad s b →
        ∀ y, B a y → B b y → a = b := by
      rintro a _ b _ y ⟨c,_,rfl⟩ ⟨d,_,h⟩
      exact (List.cons.inj h.symm).2
    apply (bundle ih B parts apart).transport
    intro v
    constructor
    · rintro ⟨v,⟨nd,sub,rfl⟩,a,⟨ha,rfl,no⟩,rfl⟩
      exact ⟨List.nodup_cons.mpr ⟨no,nd⟩,List.cons_subset.mpr ⟨ha,sub⟩,rfl⟩
    cases v with
    | nil => simp [toneWord]
    | cons a v =>
      rintro ⟨nd,sub,eq⟩
      obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
      obtain ⟨ha,sub⟩ := List.cons_subset.mp sub
      obtain ⟨he,eq⟩ := List.cons.inj (List.map_cons.trans eq)
      exact ⟨v,⟨nd,sub,eq⟩,a,⟨ha,he,no⟩,rfl⟩

def options (pad : Bool) (round : Bool) (s : Tones) :=
  stock pad .single - s.count .single +
    (stock pad .last - (s.take (firstSet round)).count .last)

theorem optionsCorrect (round : Bool) (hv : toneWord pad s v) :
    Size (pick pad v round) (options pad round s) := by
  obtain ⟨nd,sub,rfl⟩ := hv
  have small := leftSize .single nd sub
  have big := leftSize .last (v := v.take (firstSet round)) nd.take (List.Subset.trans (List.take_subset ..) sub)
  have h := small.union big (by rintro a ⟨_,e,_⟩ ⟨_,f,_⟩; rw [e] at f; contradiction)
  rw [List.map_take] at h
  apply h.transport
  intro a
  simp only [pick,singleMem pad,longMem pad,and_assoc]

end Zodiac.Window
