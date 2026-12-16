import Zodiac.Census.Statements

namespace Zodiac.Census

open Rotation Runs Counting Window Inverse Terms Projection Amend Omission
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

variable {P Q : Key Char → Prop} {m : Nat}

theorem Counts.cast (h : Counts P n) (eq : ∀ k, P k ↔ Q k) : Counts Q n := by
  obtain ⟨R,b,len,key⟩ := h
  exact ⟨R,b,len,fun k => (key k).trans (eq k)⟩

theorem Counts.adjust (h : Counts P n) (eq : n = m) : Counts P m := eq ▸ h

theorem Counts.empty (h : ∀ k, ¬ P k) : Counts P 0 :=
  ⟨fun _ => False,Size.empty fun _ t => t,fun _ m => m.elim,fun k => (iff_false_intro (h k)).symm⟩

theorem Counts.add (h : Counts P n) (g : Counts Q m) (dis : ∀ k, P k → Q k → False) :
    Counts (fun k => P k ∨ Q k) (n + m) := by
  obtain ⟨R,b,len,key⟩ := h
  obtain ⟨S,c,len',key'⟩ := g
  have apart : ∀ v, R v → S v → False := by
    intro v r s
    obtain ⟨k,rfl⟩ := label (len _ r)
    exact dis _ ((key _).mp r) ((key' _).mp s)
  exact ⟨_,b.union c apart,fun v a => a.elim (len v) (len' v),fun k => or_congr (key k) (key' k)⟩

theorem Counts.sub (h : Counts P n) (g : Counts Q m) (sub : ∀ k, Q k → P k) :
    Counts (fun k => P k ∧ ¬ Q k) (n - m) := by
  obtain ⟨R,b,len,key⟩ := h
  obtain ⟨S,c,len',key'⟩ := g
  have inside : ∀ v, S v → R v := by
    intro v s
    obtain ⟨k,rfl⟩ := label (len' _ s)
    exact (key _).mpr (sub _ ((key' _).mp s))
  exact ⟨_,b.diff c inside,fun v a => len v a.1,fun k => and_congr (key k) (not_congr (key' k))⟩

theorem Counts.words (h : Counts P n) (Q : Word → Prop) (eq : ∀ k, P k ↔ Q (z13.map k))
    (cover : ∀ x, Q x → ∃ k, z13.map k = x) : Size Q n := by
  obtain ⟨R,b,len,key⟩ := h
  apply (b.image literal (fun a ha v hv => uniqueLabel (len a ha) (len v hv))).transport
  intro x
  constructor
  · rintro ⟨v,m,rfl⟩
    obtain ⟨k,rfl⟩ := label (len _ m)
    exact (eq _).mp ((key _).mp m)
  intro m
  obtain ⟨k,rfl⟩ := cover x m
  exact ⟨_,(key k).mpr ((eq k).mpr m),rfl⟩

end Zodiac.Census
