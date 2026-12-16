import Zodiac.Truncation.Bounds

namespace Zodiac.Truncation

variable {α : Type}

structure Ordering (α : Type) where
  weight : Nat
  mass : α → Nat
  order : List α
  keep : Nat

def Ordering.good (o : Ordering α) (eligible : α → Prop) :=
  0 < o.keep ∧ o.order.Pairwise (fun a b => o.mass b ≤ o.mass a) ∧
    ∀ x, eligible x → x ∉ o.order → o.mass x = 0

def Ordering.truncate (o : Ordering α) : Component α :=
  let seen := o.order.take o.keep
  let bound := if seen.length < o.keep then 0 else (seen.getLast?.map o.mass).getD 0
  ⟨o.weight,o.mass,seen,bound⟩

def Truncated : Prop :=
  ∀ (A : Type) (eligible : A → Prop) (orders : List (Ordering A)),
    (∀ o ∈ orders, o.good eligible) → certified eligible (orders.map Ordering.truncate)

def alternatives [DecidableEq α] (alphabet text : List α) : List (Nat × α) :=
  text.zipIdx.flatMap fun entry => (alphabet.erase entry.1).map (fun a => (entry.2,a))

def VariationCount : Prop :=
  ∀ (A : Type) [DecidableEq A] (alphabet text : List A), alphabet.length = 26 →
    text.length = 45 → text ⊆ alphabet → (alternatives alphabet text).length = 1125

theorem truncated : Truncated := by
  intro A eligible orders good c hc x hx missing
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hc
  obtain ⟨pos,ranked,empty⟩ := good o ho
  change x ∉ o.order.take o.keep at missing
  change o.mass x ≤ _
  by_cases existsX : x ∈ o.order
  · have all := List.take_append_drop o.keep o.order
    rw [← all,List.mem_append] at existsX
    have after := existsX.resolve_left missing
    have long : o.keep ≤ o.order.length := by
      apply Nat.le_of_not_gt
      intro h
      rw [List.drop_eq_nil_of_le (Nat.le_of_lt h)] at after
      exact List.not_mem_nil after
    have len := List.length_take_of_le long
    rw [← all,List.pairwise_append] at ranked
    simp only [Ordering.truncate,len,Nat.lt_irrefl,ite_false]
    cases e : (o.order.take o.keep).getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff] at e
      rw [e,List.length_nil] at len
      omega
    | some a => exact ranked.2.2 _ (List.mem_of_getLast? e) x after
  rw [empty x hx existsX]
  exact Nat.zero_le _

theorem alternativesLength [DecidableEq α] (alphabet : List α) (entries : List (α × Nat))
    (good : ∀ a ∈ entries, a.1 ∈ alphabet) :
    (entries.flatMap fun entry => (alphabet.erase entry.1).map (fun a => (entry.2,a))).length =
    entries.length * (alphabet.length-1) := by
  induction entries with
  | nil => simp
  | cons e es ih =>
    have he := good e (by simp)
    specialize ih (fun a ha => good a (List.mem_cons_of_mem _ ha))
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_erase_of_mem he,ih,
      List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem variationCount : VariationCount := by
  intro A inst alphabet text size len sub
  rw [alternatives, alternativesLength]
  · rw [List.length_zipIdx,len,size]
  intro a ha
  apply sub
  have : a.1 ∈ text.zipIdx.map Prod.fst := List.mem_map.mpr ⟨_,ha,rfl⟩
  simpa using this

end Zodiac.Truncation
