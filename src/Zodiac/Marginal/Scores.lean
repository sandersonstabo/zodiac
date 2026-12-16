import Zodiac.Marginal.Recovery

namespace Zodiac.Marginal.Recovery

theorem displacement : Displacement := by
  intro α f h i j nonzero eq
  have same := h _ _ eq
  simp only [rotation,Fin.ext_iff] at same
  omega

theorem formula : Formula := by
  intro xs t h d u v hu hv
  have rest : dot xs (residual t d u) (residual t d v) = dot xs u v := by
    unfold dot
    congr 1
    apply List.map_congr_left
    intro a ha
    have ne : a ≠ t := fun e => h (e ▸ ha)
    simp [residual,ne]
  change residual t d u t * residual t d v t + dot xs _ _ + _ + _ =
    d*d + (u t * v t + dot xs u v)
  rw [rest]
  simp only [residual,ite_true]
  have xu := Nat.sub_add_cancel hu
  have xv := Nat.sub_add_cancel hv
  grind

theorem dotLinear (xs : List Char) (u v w : Vector) :
    dot xs (fun a => u a + v a) w = dot xs u w + dot xs v w := by
  induction xs <;> simp_all [dot,Nat.add_mul] <;> omega

theorem dotComm (xs : List Char) (u v : Vector) : dot xs u v = dot xs v u := by
  unfold dot
  congr 1
  exact List.map_congr_left (fun a _ => Nat.mul_comm (u a) (v a))

theorem dotZero (xs : List Char) (u : Vector) : dot xs (fun _ => 0) u = 0 := by
  induction xs <;> simp_all [dot]

theorem aggregate (xs : List Char) (ps : List Vector) (f : Vector → Vector) (v : Vector) :
    (ps.map fun p => dot xs (f p) v).sum = dot xs (fun a => total (ps.map f) a) v := by
  induction ps with
  | nil => exact (dotZero xs v).symm
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons,ih]
    exact (dotLinear xs (f p) (total (ps.map f)) v).symm

theorem residuals (ps : List Vector) (t : Char) (d : Nat) (hs : ∀ p ∈ ps, p t ≤ d) :
    total (ps.map (residual t d)) = residual t (ps.length*d) (total ps) := by
  have bounded (qs : List Vector) (hq : ∀ q ∈ qs, q t ≤ d) : total qs t ≤ qs.length*d := by
    induction qs with
    | nil => simp [total]
    | cons q qs ih =>
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add (hq q (.head _)) (ih fun r hr => hq r (.tail _ hr))
  funext a
  by_cases ha : a = t
  · subst a
    induction ps with
    | nil => simp [total,residual]
    | cons p ps ih =>
      have tail : ∀ q ∈ ps, q t ≤ d := fun q hq => hs q (.tail _ hq)
      have ub := bounded ps tail
      have ok := hs p (.head _)
      rw [List.map_cons,List.length_cons,Nat.succ_mul]
      change residual t d p t + total (ps.map (residual t d)) t =
        residual t (ps.length*d+d) (total (p::ps)) t
      rw [ih tail]
      simp only [residual,ite_true,show total (p::ps) t = p t + total ps t by rfl]
      omega
  · simp [total,residual,ha,Function.comp_def]

theorem average : Average := by
  intro xs t d ps h
  unfold independent loss
  let f := residual t d
  have inner (p : Vector) : (ps.map fun q => dot xs (f p) (f q)).sum =
      dot xs (f p) (total (ps.map f)) := by
    rw [dotComm xs (f p) (total (ps.map f)),←aggregate]
    congr 1
    exact List.map_congr_left (fun q _ => dotComm xs (f p) (f q))
  change (ps.map fun p => (ps.map fun q => dot xs (f p) (f q)).sum).sum = _
  simp only [inner]
  rw [aggregate]
  simp only [f,residuals ps t d h]

theorem scalar (a b : Nat) : 2*(a*b) ≤ a*a+b*b := by
  rcases Nat.le_total a b with h|h
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add,Nat.add_mul,show c*a=a*c from Nat.mul_comm c a]
    omega
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add,Nat.add_mul,show c*b=b*c from Nat.mul_comm c b]
    omega

theorem square (xs : List Char) (u v : Vector) : 2*dot xs u v ≤ dot xs u u + dot xs v v := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    change 2*(u a * v a + dot xs u v) ≤ (u a * u a + dot xs u u) + (v a * v a + dot xs v v)
    have head := scalar (u a) (v a)
    omega

theorem excess : Excess := by
  intro xs t d ps
  let l := loss xs t d
  let cost := fun p => l p p
  let diagonal := fun qs : List Vector => (qs.map cost).sum
  have inner (p : Vector) (qs : List Vector) :
      2*(qs.map (l p)).sum ≤ qs.length * cost p + diagonal qs := by
    induction qs with
    | nil => simp [diagonal]
    | cons q qs ih =>
      have step : 2*l p q ≤ cost p + cost q := square _ _ _
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul qs.length (cost p),
        show diagonal (q::qs) = cost q + diagonal qs by rfl]
      omega
  have outer (rs : List Vector) :
      2*(rs.map fun p => (ps.map (l p)).sum).sum ≤ ps.length * diagonal rs + rs.length * diagonal ps := by
    induction rs with
    | nil => simp [diagonal]
    | cons p rs ih =>
      have step := inner p ps
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul rs.length (diagonal ps),
        show diagonal (p::rs) = cost p + diagonal rs by rfl,Nat.mul_add ps.length (cost p) (diagonal rs)]
      omega
  have result : 2*independent xs t d ps ps ≤ ps.length * diagonal ps + ps.length * diagonal ps := outer ps
  change independent xs t d ps ps ≤ ps.length * diagonal ps
  omega

end Zodiac.Marginal.Recovery
