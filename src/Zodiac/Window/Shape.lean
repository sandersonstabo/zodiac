import Zodiac.Window.Label

namespace Zodiac.Window

open Rotation Runs Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {x v : Word}

variable {s : Tones}

def levels (n : Nat) : Tones :=
  if n = 0 then [.last,.both,.single,.other] else [.last,.both]

def shape (width need : Nat) (s : Tones) : Prop :=
  s.length = width ∧ s.take need ⊆ [.last,.both]

def volume : Nat → Nat → (Tones → Nat) → Nat
  | 0, _, f => f []
  | n+1, k, f => ((levels k).map fun t => volume n (k-1) (fun s => f (t :: s))).sum

theorem consShape {n k : Nat} {t : Tone} :
    shape (n+1) k (t :: s) ↔ t ∈ levels k ∧ shape n (k-1) s := by
  cases k with
  | zero => cases t <;> simp [shape,levels]
  | succ k => simp [shape,levels,List.cons_subset,and_left_comm]

theorem volumeCorrect {α : Type} (n k : Nat) (g : Tones → Nat) (B : Tones → α → Prop)
    (parts : ∀ s, shape n k s → Size (B s) (g s))
    (apart : ∀ s, shape n k s → ∀ t, shape n k t → ∀ a, B s a → B t a → s = t) :
    Size (fun a => ∃ s, shape n k s ∧ B s a) (volume n k g) := by
  induction n generalizing k g B with
  | zero =>
    have h := parts [] (by simp [shape])
    apply h.transport
    intro a
    simp [shape,and_assoc]
  | succ n ih =>
    let R := fun t a => ∃ s, shape n (k-1) s ∧ B (t :: s) a
    let f := fun t => volume n (k-1) fun s => g (t :: s)
    have ready : ∀ t ∈ levels k, Size (R t) (f t) := by
      intro t ht
      exact ih (k-1) (fun s => g (t :: s)) (fun s => B (t :: s))
        (fun s hs => parts _ (consShape.mpr ⟨ht,hs⟩))
        (fun s hs v hv a b c => (List.cons.inj (apart _ (consShape.mpr ⟨ht,hs⟩)
          _ (consShape.mpr ⟨ht,hv⟩) a b c)).2)
    have nd : (levels k).Nodup := by cases k <;> simp [levels]
    have res := Size.sum nd R f ready (by
      rintro t ht u hu a ⟨s,hs,b⟩ ⟨v,hv,c⟩
      exact (List.cons.inj (apart _ (consShape.mpr ⟨ht,hs⟩) _ (consShape.mpr ⟨hu,hv⟩) a b c)).1)
    apply res.transport
    intro a
    constructor
    · rintro ⟨t,ht,s,hs,b⟩
      exact ⟨t::s,consShape.mpr ⟨ht,hs⟩,b⟩
    rintro ⟨_|⟨t,s⟩,h,b⟩
    · simp [shape] at h
    obtain ⟨ht,hs⟩ := consShape.mp h
    exact ⟨t,ht,s,hs,b⟩

theorem basicEquiv (pad extend : Bool) (v : Word) :
    basic pad extend v ↔ ∃ s, shape 8 (leadingCount extend) s ∧ toneWord pad s v := by
  have same : v.take (leadingCount extend) ⊆ multiple ↔
      (v.map (tint pad)).take (leadingCount extend) ⊆ [.last,.both] := by
    rw [← List.map_take]
    constructor
    · intro h t ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      exact (multiMem pad a).mp (h ha)
    intro h a ha
    exact (multiMem pad a).mpr (h (List.mem_map_of_mem ha))
  constructor
  · rintro ⟨len,nd,sub,f⟩
    exact ⟨_,⟨by simpa using len,same.mp f⟩,nd,sub,rfl⟩
  rintro ⟨s,⟨len,pre⟩,nd,sub,rfl⟩
  exact ⟨by simpa using len,nd,sub,same.mpr pre⟩

theorem hasHead (h : toneWord pad s v) : v.take 1 ⊆ long ↔ s.take 1 ⊆ [.last] := by
  obtain ⟨nd,sub,rfl⟩ := h
  rw [← List.map_take]
  constructor
  · intro l t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact List.mem_singleton.mpr ((longMem pad a).mp (l ha)).2
  intro l a ha
  exact (longMem pad a).mpr ⟨sub (List.take_subset _ _ ha),
    List.mem_singleton.mp (l (List.mem_map_of_mem ha))⟩

end Zodiac.Window
