import Zodiac.Projection.Stock
import Zodiac.Window.Words

namespace Zodiac.Projection

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {both : Bool} {b : Char}

def grows : Word → List Word → Prop
  | _,[] => True
  | u,p :: ps => u ⊆ p ∧ p.Nodup ∧ grows p ps

def draws : Nat → List Word → Nat
  | _,[] => 1
  | n,p :: ps => (p.length - n) * draws (n+1) ps

def respects : List Word → Word → Prop
  | [],v => v = []
  | _ :: _,[] => False
  | p :: ps,c :: v => c ∈ p ∧ respects ps v

def selections (u : Word) (ps : List Word) (v : Word) := (u ++ v).Nodup ∧ respects ps v

variable {ps : List Word}

theorem growLeft (h : grows v ps) (s : w ⊆ v) : grows w ps := by
  cases ps
  · trivial
  exact ⟨List.Subset.trans s h.1,h.2⟩

theorem selectedLength (h : respects ps v) : v.length = ps.length := by
  induction ps generalizing v with
  | nil => simp [respects] at h; rw [h]; rfl
  | cons p ps ih =>
    cases v
    · cases h
    exact congrArg Nat.succ (ih h.2)

theorem cardinal (good : grows u ps) (nd : u.Nodup) : Size (selections u ps) (draws u.length ps) := by
  induction ps generalizing u with
  | nil =>
    apply (Size.single ([] : Word)).transport
    intro v
    unfold selections respects
    exact ⟨by rintro rfl; simp [nd],fun h => h.2.symm⟩
  | cons p ps ih =>
    obtain ⟨sub,clean,nested⟩ := good
    have whole : Size (fun c => c ∈ p) p.length := ⟨p,clean,rfl,fun _ => Iff.rfl⟩
    have taken : Size (fun c => c ∈ u) u.length := ⟨u,nd,rfl,fun _ => Iff.rfl⟩
    have choices := whole.diff taken (fun _ mem => sub mem)
    let B := fun (c : Char) (x : Word) => ∃ w, selections (u ++ [c]) ps w ∧ c :: w = x
    have parts : ∀ c, c ∈ p ∧ c ∉ u → Size (B c) (draws (u.length+1) ps) := by
      rintro c ⟨mem,no⟩
      have valid : (u ++ [c]).Nodup := by
        simp [List.nodup_append,nd]
        rintro _ m rfl
        exact no m
      have smaller : u ++ [c] ⊆ p := by
        intro a ha
        rcases List.mem_append.mp ha with used|last
        · exact sub used
        exact (List.mem_singleton.mp last).symm ▸ mem
      have rem := ih (growLeft nested smaller) valid
      rw [List.length_append,List.length_singleton] at rem
      exact rem.image (List.cons c) (fun _ _ _ _ eq => (List.cons.inj eq).2)
    have disjoint : ∀ a, a ∈ p ∧ a ∉ u → ∀ b, b ∈ p ∧ b ∉ u →
        ∀ y, B a y → B b y → a = b := by
      rintro a _ b _ y ⟨v,_,rfl⟩ ⟨w,_,eq⟩
      exact (List.cons.inj eq.symm).1
    apply (bundle choices B parts disjoint).transport
    intro v
    constructor
    · rintro ⟨c,⟨mem,_⟩,v,⟨fresh,ok⟩,rfl⟩
      exact ⟨by simpa using fresh,mem,ok⟩
    cases v with
    | nil => rintro ⟨_,h⟩; cases h
    | cons c v =>
      rintro ⟨fresh,h⟩
      have no : c ∉ u := fun m => (List.nodup_append.mp fresh).2.2 c m c (.head _) rfl
      exact ⟨c,⟨h.1,no⟩,v,⟨by simpa using fresh,h.2⟩,rfl⟩

end Zodiac.Projection
