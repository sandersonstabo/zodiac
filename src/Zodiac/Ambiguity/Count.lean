import Zodiac.Ambiguity.Ways

namespace Zodiac.Ambiguity

open Rotation Runs Counting Window Inverse Terms
open Projection (grows respects selections selectedLength)
open Conjunction (short readOff sequence big)

set_option maxRecDepth 8192
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {ps : List Word} {p : Word} {event : Nat → Bool}

theorem nextChoice (nd : u.Nodup) (good : grows u (p::ps)) (h : a ∈ p ∧ a ∉ u) :
    grows (u ++ [a]) ps ∧ (u ++ [a]).Nodup := by
  refine ⟨Projection.growLeft good.2.2 ?_,?_⟩
  · intro b hb
    rcases List.mem_append.mp hb with m|m
    · exact good.1 m
    exact (List.mem_singleton.mp m).symm ▸ h.1
  simp [List.nodup_append,nd]
  rintro _ m rfl
  exact h.2 m

def group (q : Word) (event : Nat → Bool) (u : Word) (ps : List Word) (a : Char) (v : Word) :=
  ∃ w, drawn q event (u ++ [a]) ps w ∧ a::w = v

theorem classify (q : Word) (v : Word) :
    drawn q event u (p::ps) v ↔ ∃ a, (a ∈ p ∧ a ∉ u) ∧ group q event u ps a v := by
  constructor
  · cases v with
    | nil => exact fun h => False.elim h.1.2
    | cons a r =>
      rintro ⟨⟨nd,h⟩,yes⟩
      have no : a ∉ u := fun m => (List.nodup_append.mp nd).2.2 a m a (.head _) rfl
      exact ⟨a,⟨h.1,no⟩,r,⟨⟨by simpa using nd,h.2⟩,by simpa using yes⟩,rfl⟩
  rintro ⟨a,⟨m,_⟩,w,⟨⟨nd,h⟩,yes⟩,rfl⟩
  exact ⟨⟨by simpa using nd,m,h⟩,by simpa using yes⟩

theorem count (q : Word) (event : Nat → Bool) (good : grows u ps) (nd : u.Nodup) :
    Size (drawn q event u ps) (ways q event u.length (marked q u).length ps) := by
  induction ps generalizing u with
  | nil =>
    rw [ways]
    split
    · rename_i yes
      apply (Size.single ([] : Word)).transport
      intro v
      constructor
      · rintro rfl
        exact ⟨⟨by simpa, rfl⟩,by simpa⟩
      exact fun h => (show v = [] from h.1.2).symm
    rename_i no
    apply Size.empty
    rintro v ⟨h,m⟩
    rw [show v = [] from h.2,List.append_nil] at m
    exact no m
  | cons p ps ih =>
    obtain ⟨inSet,outSet⟩ := sizes q good.1 nd good.2.1
    have step : ∀ c, c ∈ p ∧ c ∉ u → Size (group q event u ps c)
        (ways q event (u.length+1) ((marked q u).length + if c ∈ q then 1 else 0) ps) := by
      intro c hc
      obtain ⟨f,h⟩ := nextChoice nd good hc
      have s := ih f h
      rw [List.length_append,List.length_singleton,appendLength] at s
      exact s.image (List.cons c) (fun _ _ _ _ eq => (List.cons.inj eq).2)
    have inj : ∀ a b y, group q event u ps a y → group q event u ps b y → a = b := by
      rintro _ _ _ ⟨_,_,rfl⟩ ⟨_,_,eq⟩
      exact (List.cons.inj eq.symm).1
    have left := bundle (m:=ways q event (u.length+1) ((marked q u).length+1) ps)
      inSet (group q event u ps) (fun c h => by simpa [h.2] using step c h.1)
      (fun a _ b _ => inj a b)
    have right := bundle (m:=ways q event (u.length+1) (marked q u).length ps)
      outSet (group q event u ps) (fun c h => by simpa [h.2] using step c h.1)
      (fun a _ b _ => inj a b)
    rw [ways]
    apply (left.union right ?_).transport
    · intro v
      rw [classify q]
      constructor
      · rintro (⟨c,h,g⟩|⟨c,h,g⟩) <;> exact ⟨c,h.1,g⟩
      rintro ⟨c,h,g⟩
      by_cases mem : c ∈ q
      · exact .inl ⟨c,⟨h,mem⟩,g⟩
      exact .inr ⟨c,⟨h,mem⟩,g⟩
    rintro v ⟨a,f,x⟩ ⟨b,g,y⟩
    exact g.2 (inj a b v x y ▸ f.2)

end Zodiac.Ambiguity
