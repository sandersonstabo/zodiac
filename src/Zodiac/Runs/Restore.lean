import Zodiac.Runs.Five

namespace Zodiac.Runs

open Rotation

variable {α : Type} [DecidableEq α] {k : Key α} {t : Nat} {c : Char}

theorem unpatched (h : repair k t c) (m : t ≤ 13) : reset k (k c) true t := by
  constructor
  · intro b other
    have erase : project k b (z13.take t ++ c :: z13.drop t) = project k b z13 := by
      unfold project
      rw [List.filter_append,List.filter_cons_of_neg (by simp [Ne.symm other]),← List.filter_append,
        List.take_append_drop]
    rw [← erase]
    exact h b
  change t ≤ 13 ∧ release k (k c) z13 z32 t
  obtain ⟨cycle,nd,⟨n,l⟩,r⟩ := h (k c)
  have split : project k (k c) (z13.take t ++ c :: z13.drop t) =
      project k (k c) (z13.take t) ++ [c] ++ project k (k c) (z13.drop t) := by
    simp [project]
  rw [split] at l
  refine ⟨m,cycle,nd,⟨n,List.IsInfix.trans ?_ l⟩,⟨n,List.IsInfix.trans ?_ l⟩,r⟩
  · exact ⟨[],[c] ++ project k (k c) (z13.drop t),by simp⟩
  exact ⟨project k (k c) (z13.take t) ++ [c],[],by simp⟩

theorem missing (h : repair k t c) (cut : t = 5 ∨ t = 6) (eq : k '0' = k 'M') : c = 'M' := by
  let pre := z13.take t ++ c :: z13.drop t
  have erase (w : Word) := prune (rfl : k '0' = k '0') eq.symm w
  have all : Common (retain ['0','M'] pre) (retain ['0','M'] z32) :=
    erase pre ▸ erase z32 ▸ filter_common (fun s => ['0','M'].contains s) (h (k '0'))
  by_cases e : c = 'M'
  · exact e
  have bad : List.IsInfix ['0','0'] (retain ['0','M'] pre) := by
    by_cases circled : c = '0'
    · subst c
      unfold pre
      rcases cut with rfl|rfl <;> decide +kernel
    have same : retain ['0','M'] pre = retain ['0','M'] z13 := by
      unfold pre retain
      rw [List.filter_append,List.filter_cons_of_neg (by simp [circled,e]),← List.filter_append,
        List.take_append_drop]
    rw [same]
    decide +kernel
  have clash : 'M' = '0' := doubled all (.inl bad) (.inr (by decide +kernel))
  exact ((by decide : 'M' ≠ '0') clash).elim

def exampleKey (merge : Bool) : Key Char :=
  fun s => match s with
  | 'z' | 'A' => 'A'
  | 'E' | 'k' => 'B'
  | 'N' | '[' => 'C'
  | '0' | 'M' => 'D'
  | 'K' | 'f' => if merge then 'B' else 'E'
  | 'C' => 'F'
  | '9' => 'G'
  | 'O' => 'H'
  | _ => 'I'

def traceOK (k : Key Char) (i : Nat) :=
  let x := z13.take i ++ 'M' :: z13.drop i
  ∀ a ∈ ((x ++ z32).map k).eraseDups,
    let l := project k a x
    let r := project k a z32
    let cyc := (r ++ l).eraseDups
    cyc.Nodup ∧ List.IsInfix l (copies cyc 4) ∧ List.IsInfix r (copies cyc 4)

instance (k : Key Char) (i : Nat) : Decidable (traceOK k i) := by unfold traceOK; infer_instance

theorem restore {f : Key Char} (ok : traceOK f t) : repair f t 'M' := by
  let x := z13.take t ++ 'M' :: z13.drop t
  intro a
  by_cases seen : a ∈ (x ++ z32).map f
  · obtain ⟨nd,l,r⟩ := ok a (List.mem_eraseDups.mpr seen)
    exact ⟨_,nd,⟨4,l⟩,4,r⟩
  have nil : ∀ text : Word, text ⊆ x ++ z32 → project f a text = [] := by
    intro text sub
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro s mem
    obtain ⟨m,h⟩ := List.mem_filter.mp mem
    exact seen (List.mem_map.mpr ⟨s,sub m,of_decide_eq_true h⟩)
  rw [nil _ (fun _ h => List.mem_append_left _ h),nil _ (fun _ h => List.mem_append_right _ h)]
  exact ⟨[],.nil,⟨0,[],[],rfl⟩,0,[],[],rfl⟩

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 2048

theorem oneSkip : OneSkip := by
  constructor
  · intro α inst k t c ok h i j r
    obtain ⟨rfl,rfl,_,_,cut,pat⟩ := five (unpatched h ok) r
    have same : k '0' = k 'M' := r.2.2 3 (by decide)
    exact ⟨rfl,rfl,missing h cut same,cut,pat⟩
  intro merge
  have check : ∀ b : Bool, let f := exampleKey b
      alphabetic f ∧ (∀ t ∈ List.range 5, link f (1+t) (6+t)) ∧
      (f 'E' = f 'K' ↔ b = true) ∧ traceOK f 5 ∧ traceOK f 6 := by
    unfold alphabetic link
    decide +kernel
  obtain ⟨abc,seq,same,left,right⟩ := check merge
  exact ⟨_,abc,⟨by decide,by decide,fun t ht => seq t (List.mem_range.mpr ht)⟩,same,restore left,restore right⟩

end Zodiac.Runs
