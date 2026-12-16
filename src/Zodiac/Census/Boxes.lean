import Zodiac.Projection.Nested
import Zodiac.Census.Sizes

namespace Zodiac.Census

open Rotation Runs Counting Window Inverse Terms Projection Amend Omission
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

abbrev Boxes := List Word

variable {prior ds : Boxes} {d : Word} {c : Char}

def bits : Word → Nat
  | [] => 0
  | a :: as => 2 ^ a.toNat ||| bits as

def different : Word → Bool
  | [] => true
  | c :: cs => !(bits cs).testBit c.toNat && different cs

def paid (p d : Word) := (bits p &&& bits d) == bits p

def check (prior : Boxes) (d : Word) :=
  different d && prior.all (fun p => paid p d || (bits p &&& bits d) == 0)

def clearStep (prior : Boxes) (d : Word) :=
  d.Nodup ∧ ∀ p ∈ prior, ∀ x ∈ p, (x ∈ d ↔ paid p d = true)

theorem contained : (bits d).testBit c.toNat = true ↔ c ∈ d := by
  induction d with
  | nil => simp [bits]
  | cons a u ih =>
    simp only [bits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      Char.toNat_inj,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem distinct (u : Word) (h : different u) : u.Nodup := by
  induction u with
  | nil => simp
  | cons a u ih =>
    obtain ⟨no,ok⟩ := Bool.and_eq_true_iff.mp h
    exact List.nodup_cons.mpr ⟨fun m => by rw [contained.mpr m] at no;contradiction,ih ok⟩

theorem verified (ok : check prior d) : clearStep prior d := by
  obtain ⟨nd,test⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨distinct _ nd,?_⟩
  intro p hp a ha
  have mem := contained.mpr ha
  have costly {q : Nat} (h : bits p &&& bits d = q) :
      (bits d).testBit a.toNat = q.testBit a.toNat := by
    rw [← h,Nat.testBit_and,mem,Bool.true_and]
  rw [← contained]
  constructor
  · intro yes
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp test _ hp) with x|x
    · exact x
    rw [costly (beq_iff_eq.mp x)] at yes
    simp at yes
  intro hit
  exact (costly (beq_iff_eq.mp hit)).trans mem

def price (prior : Boxes) (d : Word) :=
  (prior.filter fun p => paid p d).length

def uniform : Boxes → Boxes → Bool
  | _,[] => true
  | prior,d :: ds => check prior d && uniform (prior ++ [d]) ds

def paths : Boxes → Boxes → Nat
  | _,[] => 1
  | prior,d :: ds => (d.length - price prior d) * paths (prior ++ [d]) ds

theorem nextChoice (h : respects prior u) (m : c ∈ d) :
    respects (prior ++ [d]) (u ++ [c]) := by
  induction prior generalizing u with
  | nil => rw [show u = [] from h];exact ⟨m,rfl⟩
  | cons p ps ih =>
    cases u
    · cases h
    exact ⟨h.1,ih h.2⟩

theorem priorLength (h : respects prior u) (ok : clearStep prior d) :
    (u.filter fun c => d.contains c).length = price prior d := by
  induction prior generalizing u with
  | nil => rw [show u = [] from h];rfl
  | cons p ps ih =>
    cases u with
    | nil => cases h
    | cons c u =>
      have sub := ih h.2 ⟨ok.1,fun s m => ok.2 s (List.mem_cons_of_mem p m)⟩
      have eq : d.contains c = paid p d := by
        apply Bool.eq_iff_iff.mpr
        rw [List.contains_iff_mem]
        exact ok.2 p (.head _) c h.1
      unfold price at sub ⊢
      simp only [List.filter_cons,eq]
      split <;> simp only [List.length_cons,sub]

theorem choices (h : respects prior u) (nd : u.Nodup) (ok : clearStep prior d) :
    Size (fun c => c ∈ d ∧ c ∉ u) (d.length - price prior d) := by
  have all : Size (fun c => c ∈ d) d.length := ⟨_,ok.1,rfl,fun _ => Iff.rfl⟩
  have taken : Size (fun c => c ∈ u ∧ c ∈ d) (price prior d) :=
    ⟨_,(List.filter_sublist).nodup nd,priorLength h ok,fun _ => by simp⟩
  apply (all.diff taken (fun _ m => m.2)).transport
  intro c
  simp
  grind

theorem cardinal (same : uniform prior ds) (h : respects prior u) (nd : u.Nodup) :
    Size (selections u ds) (paths prior ds) := by
  induction ds generalizing prior u with
  | nil =>
    apply (Size.single ([] : Word)).transport
    intro v
    unfold selections respects
    exact ⟨by rintro rfl; simp [nd],fun y => y.2.symm⟩
  | cons d ds ih =>
    obtain ⟨clear,next⟩ := Bool.and_eq_true_iff.mp same
    have ok : clearStep prior d := verified clear
    let B := fun (c : Char) (x : Word) => ∃ w, selections (u ++ [c]) ds w ∧ c :: w = x
    have parts (c : Char) (m : c ∈ d ∧ c ∉ u) : Size (B c) (paths (prior ++ [d]) ds) := by
      have valid : (u ++ [c]).Nodup := by
        simp [List.nodup_append,nd]
        rintro _ t rfl
        exact m.2 t
      have tail := ih next (nextChoice h m.1) valid
      exact tail.image (List.cons c) (fun _ _ _ _ eq => (List.cons.inj eq).2)
    have separate : ∀ a, a ∈ d ∧ a ∉ u → ∀ b, b ∈ d ∧ b ∉ u →
        ∀ y, B a y → B b y → a = b := by
      rintro a _ b _ y ⟨v,_,rfl⟩ ⟨w,_,eq⟩
      exact (List.cons.inj eq.symm).1
    apply (bundle (choices h nd ok) B parts separate).transport
    intro v
    constructor
    · rintro ⟨c,⟨mem,_⟩,v,⟨fresh,ok⟩,rfl⟩
      exact ⟨by simpa using fresh,mem,ok⟩
    cases v with
    | nil => rintro ⟨_,impossible⟩;cases impossible
    | cons c v =>
      rintro ⟨fresh,legal⟩
      have no : c ∉ u := fun m => (List.nodup_append.mp fresh).2.2 c m c (.head _) rfl
      exact ⟨c,⟨legal.1,no⟩,v,⟨by simpa using fresh,legal.2⟩,rfl⟩

end Zodiac.Census
