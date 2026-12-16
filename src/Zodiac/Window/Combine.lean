import Zodiac.Window.Shape

namespace Zodiac.Window

open Rotation Runs Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {x v : Word}

variable {s : Tones}

def total (pad extend : Bool) (g : Tones → Nat) :=
  volume 8 (leadingCount extend) (fun s => weight pad s * g s)

theorem forShape (h : shape 8 (leadingCount extend) s) (hv : toneWord pad s v) :
    basic pad extend v := (basicEquiv ..).mpr ⟨s,h,hv⟩

theorem alternatives {α : Type} (pad extend : Bool) (B : Word → α → Prop) (g : Tones → Nat)
    (parts : ∀ s v, basic pad extend v → toneWord pad s v → Size (B v) (g s))
    (apart : ∀ a, basic pad extend a → ∀ b, basic pad extend b → ∀ x, B a x → B b x → a = b) :
    Size (fun x => ∃ v, basic pad extend v ∧ B v x) (total pad extend g) := by
  let family := fun s x => ∃ v, toneWord pad s v ∧ B v x
  have step : ∀ s, shape 8 (leadingCount extend) s → Size (family s) (weight pad s * g s) := by
    intro s h
    exact bundle (weightCorrect pad s) B (fun v hv => parts s v (forShape h hv) hv)
      (fun a ha b hb => apart a (forShape h ha) b (forShape h hb))
  have count := volumeCorrect 8 (leadingCount extend) _ family step (by
    rintro s hs t ht x ⟨a,ha,pa⟩ ⟨b,hb,pb⟩
    have eq := apart a (forShape hs ha) b (forShape ht hb) x pa pb
    rw [← ha.2.2,← hb.2.2,eq])
  apply count.transport
  intro x
  constructor
  · rintro ⟨s,hs,v,hv,p⟩
    exact ⟨v,forShape hs hv,p⟩
  rintro ⟨v,b,p⟩
  obtain ⟨s,h,hv⟩ := (basicEquiv ..).mp b
  exact ⟨s,h,v,hv,p⟩

def openChoice (pad : Bool) (s : Tones) : Bool :=
  decide (s.take 1 ⊆ [.last] ∧ 0 < options pad true s)

def choice (pad : Bool) (s : Tones) : Bool :=
  openChoice pad s && options pad false s == 1

def loneValue (pad : Bool) (s : Tones) :=
  if s.take 1 ⊆ [.last] then options pad true s * options pad false s else 0

def amount (pad extend : Bool) (c : Tones → Bool) :=
  total pad extend (fun s => if c s then 1 else 0)

theorem literalCount {P : Word → Prop} (pad extend : Bool) (c : Tones → Bool)
    (cover : ∀ x, P x → ∃ v, basic pad extend v ∧ literal v = x)
    (valid : ∀ s v, basic pad extend v → toneWord pad s v → (P (literal v) ↔ c s = true)) :
    Size P (amount pad extend c) := by
  let B := fun v x => literal v = x ∧ P x
  have step : ∀ s v, basic pad extend v → toneWord pad s v →
      Size (B v) (if c s then 1 else 0) := by
    intro s v b hv
    split
    · rename_i h
      apply (Size.single (literal v)).transport
      intro x
      exact ⟨by rintro rfl; exact ⟨rfl,(valid s v b hv).mpr h⟩,And.left⟩
    rename_i h
    apply Size.empty
    rintro x ⟨rfl,p⟩
    exact h ((valid s v b hv).mp p)
  have all := alternatives pad extend B (fun s => if c s then 1 else 0) step
    (fun a ha b hb x u v => uniqueLabel ha.1 hb.1 (u.1.trans v.1.symm))
  apply all.transport
  intro x
  constructor
  · rintro ⟨v,_,_,p⟩
    exact p
  intro p
  obtain ⟨v,b,eq⟩ := cover x p
  exact ⟨v,b,eq,p⟩

theorem separateTotal (pad extend : Bool) : Size (separate pad extend) (amount pad extend (fun _ => true)) := by
  apply literalCount
  · intro x h
    obtain ⟨k,b,rfl⟩ := (variableKey pad extend x).mp h
    exact ⟨_,b,encode k⟩
  intro s v b _
  obtain ⟨k,rfl⟩ := label b.1
  exact ⟨fun _ => rfl,fun _ => (variableKey ..).mpr ⟨k,b,rfl⟩⟩

theorem fromFixed (h : fixed pad extend x) : ∃ v, basic pad extend v ∧ literal v = x := by
  obtain ⟨k,b,rfl⟩ := (extension ..).mp h
  exact ⟨_,b.1,encode k⟩

theorem fixedTotal (pad extend : Bool) : Size (fixed pad extend) (amount pad extend (openChoice pad)) := by
  apply literalCount pad extend _ (fun _ => fromFixed)
  intro s v b hv
  rw [fixedIff hv b.1,hasHead hv]
  simp [b,openChoice]

theorem forcedTotal (pad extend : Bool) : Size (forced pad extend) (amount pad extend (choice pad)) := by
  apply literalCount pad extend _ (fun _ h => fromFixed h.1)
  intro s v b hv
  rw [forcedIff hv b.1,hasHead hv]
  simp [b,choice,openChoice,and_assoc]

end Zodiac.Window
