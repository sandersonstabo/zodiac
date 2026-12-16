import Zodiac.Emission.Capacity

namespace Zodiac.Emission.Capacity

theorem positive (sizes : List Nat) (p : Prior) (m : Nat) (hm : m ∈ sizes) (h : 0 < p m) :
    0 < total sizes p := by
  induction sizes with
  | nil => contradiction
  | cons a sizes ih =>
    change 0 < p a + total sizes p
    rcases List.mem_cons.mp hm with rfl|rest
    · omega
    · have := ih rest
      omega

theorem positiveProduct (es : List Event) (f : Event → Nat) (h : ∀ e ∈ es, 0 < f e) :
    0 < (es.map f).prod := by
  induction es with
  | nil => exact Nat.zero_lt_one
  | cons e es ih =>
    exact Nat.mul_pos (h e (.head _)) (ih fun a ha => h a (.tail _ ha))

theorem integratedDefined (sizes : List Nat) (p : Prior) (es : List Event)
    (h : Admissible sizes p es) : Defined (integrated sizes p es) := by
  obtain ⟨valid,m,hm,hp,law⟩ := h
  exact ⟨positive sizes (observed p es) m hm
      (Nat.mul_pos hp (positiveProduct es (fun e => e.law m) law)),
    Nat.mul_pos (positive sizes p m hm hp) (positiveProduct es Event.scale valid)⟩

theorem observeFirst (p : Prior) (e : Event) (es : List Event) :
    observed p (e::es) = observed (update p e) es := by
  funext m
  simp [observed,update,Nat.mul_assoc]

theorem marginalization : Marginalization := by
  intro sizes p es h
  have valid := integratedDefined sizes p es h
  refine ⟨?_,valid,?_⟩
  · induction es generalizing p with
    | nil => exact ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
    | cons e es ih =>
      obtain ⟨hd,m,hm,hp,law⟩ := h
      have hu : 0 < update p e m := Nat.mul_pos hp (law e (.head _))
      have admissible : Admissible sizes (update p e) es :=
        ⟨fun a ha => hd a (.tail _ ha),m,hm,hu,fun a ha => law a (.tail _ ha)⟩
      have tail := ih _ admissible (integratedDefined _ _ _ admissible)
      exact ⟨Nat.mul_pos (positive _ _ m hm hu) tail.1,
        Nat.mul_pos (Nat.mul_pos (positive _ _ m hm hp) (hd e (.head _))) tail.2⟩
  · clear valid
    induction es generalizing p with
    | nil =>
      have same : observed p [] = p := by funext m; simp [observed]
      simp [sample,EqualValue,integrated,same]
    | cons e es ih =>
      obtain ⟨hd,m,hm,hp,law⟩ := h
      have step := ih (update p e)
        ⟨fun a ha => hd a (.tail _ ha),m,hm,Nat.mul_pos hp (law e (.head _)),
          fun a ha => law a (.tail _ ha)⟩
      simp only [EqualValue,integrated] at step
      simp only [sample,combine,conditional,EqualValue,integrated,observeFirst,List.map_cons,List.prod_cons]
      calc
        _ = total sizes p * e.scale * ((sample sizes (update p e) es).1 *
            (total sizes (update p e) * (es.map Event.scale).prod)) := by ac_rfl
        _ = _ := by rw [step]; ac_rfl

theorem observeLast (p : Prior) (es : List Event) (e : Event) :
    observed p (es ++ [e]) = update (observed p es) e := by
  funext m
  simp [observed,update,List.prod_append,Nat.mul_assoc]

theorem updateRule : UpdateRule := by
  intro sizes p es e h
  obtain ⟨hd,m,hm,hp,law⟩ := h
  have last : e ∈ es ++ [e] := by simp
  constructor
  · have can : 0 < observed p es m :=
      Nat.mul_pos hp (positiveProduct es (fun a => a.law m)
        (fun a ha => law a (List.mem_append_left _ ha)))
    exact ⟨positive _ _ m hm (Nat.mul_pos can (law e last)),
      Nat.mul_pos (positive sizes _ m hm can) (hd e last)⟩
  · simp only [EqualValue,increment,conditional,integrated,observeLast,List.map_append,
      List.map_cons,List.map_nil,List.prod_append,List.prod_cons,List.prod_nil,Nat.mul_one]
    ac_rfl

theorem rescale (sizes : List Nat) (p : Prior) (s : Nat) :
    total sizes (fun m => s*p m) = s*total sizes p := by
  induction sizes with
  | nil => simp [total]
  | cons a sizes ih =>
    change s*p a + total sizes _ = s*(p a + total sizes p)
    rw [Nat.mul_add,ih]

theorem shortInvariant : ShortInvariant := by
  intro sizes p unit es h
  have eq : observed p (unit::es) = fun m => unit.scale * observed p es m := by
    funext m
    simp only [observed,List.map_cons,List.prod_cons,h]
    ac_rfl
  simp only [integrated,EqualValue,eq,rescale,List.map_cons,List.prod_cons]
  ac_rfl

end Zodiac.Emission.Capacity
