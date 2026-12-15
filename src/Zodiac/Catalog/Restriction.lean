import Zodiac.Catalog.Statements
import Zodiac.Rotation.Exclusions

namespace Zodiac.Catalog

open Rotation

variable {s t l r : Word} {i j k : Char}

theorem keep : i ∈ retain s t ↔ i ∈ t ∧ i ∈ s := by
  simp [retain]

theorem narrow (sub : s ⊆ t) (w : Word) : (retain t w).filter s.contains = retain s w := by
  unfold retain
  rw [List.filter_filter]
  apply List.filter_congr
  intro i _
  by_cases hi : i ∈ s
  · simp [hi,sub hi]
  simp [hi]

theorem Allowed.subset (h : Allowed t) (sub : s ⊆ t) : Allowed s := by
  have small := filter_common s.contains h
  rwa [narrow sub,narrow sub] at small

theorem reversed (h : Common l r) : Common l.reverse r.reverse := by
  obtain ⟨c,nd,left,right⟩ := h
  have flip {u : Word} (frag : Fragment c u) : Fragment c.reverse u.reverse := by
    obtain ⟨n,a⟩ := frag
    exact ⟨n,by simpa [copies,List.reverse_flatten] using a.reverse⟩
  exact ⟨c.reverse,List.pairwise_reverse.mpr (List.Pairwise.imp Ne.symm nd),flip left,flip right⟩

theorem shared (h : Common l r) (a : List.IsInfix [i,j] l) (b : List.IsInfix [i,k] r) :
    j = k := by
  obtain ⟨_,a',b'⟩ := common_walk h
  exact (show _ = j from (walk_segment a' a).1).symm.trans (walk_segment b' b).1

def double (l r : Word) (a b : Char) :=
  (List.IsInfix [a,a] l ∨ List.IsInfix [a,a] r) ∧ (b ∈ l ∨ b ∈ r) ∧ b ≠ a

def objection (s : Word) : Prop :=
  let l := retain s z13
  let r := retain s z32
  match s with
  | [a,b] => double l r a b ∨ double l r b a
  | [a,b,c] => b ≠ c ∧ ((List.IsInfix [a,b] l ∧ List.IsInfix [a,c] r) ∨
    (List.IsInfix [a,b] l.reverse ∧ List.IsInfix [a,c] r.reverse))
  | _ => False

instance (a b : Char) (l r : Word) : Decidable (double l r a b) := by
  unfold double
  infer_instance

instance (s : Word) : Decidable (objection s) := by
  unfold objection
  dsimp only
  split <;> infer_instance

theorem contradiction (bad : objection s) : ¬Allowed s := by
  intro good
  have no {a b : Char} (q : double (retain s z13) (retain s z32) a b) :=
    q.2.2 (doubled good q.1 q.2.1)
  unfold objection at bad
  dsimp only at bad
  split at bad
  · exact bad.elim no no
  · rcases bad with ⟨ne,(⟨a,b⟩|⟨a,b⟩)⟩
    · exact ne (shared good a b)
    exact ne (shared (reversed good) a b)
  exact bad

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem forbiddenFails : ∀ e ∈ forbidden, objection e := by decide +kernel

theorem Allowed.clear (h : Allowed s) : Clear s :=
  fun e he sub => contradiction (forbiddenFails e he) (h.subset sub)

theorem witnessed : ∀ c ∈ cycles, c.Nodup ∧
    List.IsInfix (retain c z13) (copies c 3) ∧ List.IsInfix (retain c z32) (copies c 3) :=
  by decide +kernel

theorem Inside.allowed (h : Inside s) : Allowed s := by
  obtain ⟨c,hc,sub⟩ := h
  obtain ⟨nd,l,r⟩ := witnessed c hc
  exact Allowed.subset (t := c) ⟨c,nd,⟨3,l⟩,⟨3,r⟩⟩ sub

end Zodiac.Catalog
