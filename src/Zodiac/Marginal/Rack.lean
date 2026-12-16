import Zodiac.Marginal.Draws

namespace Zodiac.Marginal.Coincidence

open Rotation Counting Distance

theorem byLetter (c : Stock) (v : PairChoice) (a : Char) (ha : a ∈ Partial.alphabet) :
    Size (label (remains c v) a) (free c v a) := by
  have num : Size (fun i => i < free c v a) (free c v a) :=
    ⟨List.range _,List.nodup_range,List.length_range,fun _ => List.mem_range⟩
  have bucket := num.image (fun i => (a,i)) (fun _ _ _ _ eq => (Prod.mk.inj eq).2)
  apply bucket.transport
  rintro ⟨b,i⟩
  constructor
  · rintro ⟨j,hi,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨⟨ha,hi⟩,rfl⟩
  · rintro ⟨⟨_,hi⟩,same⟩
    exact ⟨i,by simpa only [←same] using hi,Prod.ext same.symm rfl⟩

theorem tally (xs : Word) (sub : xs ⊆ Partial.alphabet) :
    countUse xs Partial.alphabet = xs.length := by
  induction xs with
  | nil => simp [countUse,List.map_const']
  | cons a xs ih =>
    rw [usageStep _ _ _ (by decide +kernel),ite_eq_left (sub (.head _)),ih (fun _ h => sub (.tail _ h))]
    rfl

theorem inside (v : PairChoice) (hv : injective v) : used v ⊆ Partial.alphabet := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  apply hv.2
  rw [←(blockParameterization.1 v).2]
  exact List.mem_map.mpr ⟨x,(show short ⊆ z13 by decide +kernel) hx,rfl⟩

theorem balance (c : Stock) (hc : adequate c) (v : PairChoice) (hv : injective v) :
    total (free c v) + 8 = total c := by
  have nd : (used v).Nodup := (keyIff v).mp hv.1
  have cost : countUse (used v) Partial.alphabet = 8 :=
    (tally _ (inside v hv)).trans (by rw [used,List.length_map]; rfl)
  have add (xs : Word) (h : xs ⊆ Partial.alphabet) :
      (xs.map (free c v)).sum + countUse (used v) xs = (xs.map c).sum := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have eq := ih (fun _ hx => h (.tail _ hx))
      have enough : (used v).count a ≤ c a :=
        Nat.le_trans (List.nodup_iff_count.mp nd a) (hc.2 a (h (.head _)))
      simp only [countUse,List.map_cons,List.sum_cons] at eq ⊢
      rw [show free c v a = c a - (used v).count a from rfl]
      omega
  rw [← cost]
  exact add _ (fun _ h => h)

theorem remainingSize (c : Stock) (hc : adequate c) (v : PairChoice) (hv : injective v) :
    Size (remains c v) (total c-8) := by
  have nd : Partial.alphabet.Nodup := by decide +kernel
  have s := Size.sum nd (label (remains c v)) (free c v) (byLetter c v)
    (fun _ _ _ _ _ x y => x.2.symm.trans y.2)
  rw [← balance c hc v hv,Nat.add_sub_cancel]
  apply s.transport
  intro x
  constructor
  · rintro ⟨_,_,hx,_⟩
    exact hx
  exact fun h => ⟨x.1,h.1,h,rfl⟩

theorem odds : Odds := by
  intro c hc v hv
  have r := remainingSize c hc v hv
  have t := ((splitChoice v).mp hv).1
  have p := prescribed _ _ _ (triples v) 21 r t.2.1 (fun a h => byLetter c v a (t.1 h))
  have nd : (used v).Nodup := (keyIff v).mp hv.1
  have index : used v = [v.right.b,v.e,v.right.a,v.left.a,v.left.b,v.left.c,v.right.c,v.hook] := rfl
  have x := nd.count_of_mem (show v.right.b ∈ used v by simp [index])
  have y := nd.count_of_mem (show v.right.a ∈ used v by simp [index])
  have z := nd.count_of_mem (show v.left.b ∈ used v by simp [index])
  refine ⟨unrestricted _ _ _ r,?_⟩
  rw [show (triples v).length = 3 from rfl,Nat.sub_sub] at p
  simp only [triples,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one,
    free,x,y,z,←Nat.mul_assoc] at p
  exact p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem examples : Examples := by
  intro v hv txt
  obtain ⟨c,d,_,x,y,_⟩ := stocks
  change [v.right.b,v.e,v.right.a,v.left.a,v.left.b] = ['O','F','T','H','E'] at txt
  simp only [List.cons.injEq] at txt
  obtain ⟨a,_,n,_,o,_⟩ := txt
  obtain ⟨e₁,e₂⟩ := odds _ c v hv
  obtain ⟨l₁,l₂⟩ := odds _ d v hv
  rw [x] at e₁
  rw [y] at l₁
  rw [x,ways,a,n,o] at e₂
  rw [y,ways,a,n,o] at l₂
  exact ⟨e₁,e₂,l₁,l₂⟩

end Zodiac.Marginal.Coincidence
