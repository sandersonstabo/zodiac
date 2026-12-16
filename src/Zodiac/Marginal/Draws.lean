import Zodiac.Marginal.Deal

namespace Zodiac.Marginal.Coincidence

open Rotation Counting Distance

def without (r : Rack) (a : Slot) (x : Slot) := r x ∧ a ≠ x

theorem less {r : Rack} {m : Nat} {x : Slot} (h : Size r m) (hx : r x) :
    Size (without r x) (m-1) :=
  h.diff (Size.single x) (by rintro _ rfl; exact hx)

theorem front {r : Rack} {a : Slot} {w : Deal} {n : Nat} :
    draws r (n+1) (a::w) ↔ r a ∧ draws (without r a) n w := by
  constructor
  · rintro ⟨hw,nd,len⟩
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    exact ⟨hw _ (.head _),fun b hb => ⟨hw _ (.tail _ hb),by rintro rfl; contradiction⟩,
      tail,Nat.succ.inj len⟩
  · rintro ⟨ha,h,nd,len⟩
    refine ⟨?_,List.nodup_cons.mpr ⟨fun bad => (h a bad).2 rfl,nd⟩,by simp [len]⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hr
    · exact ha
    exact (h b hr).1

theorem prepend {r : Rack} {m k : Nat} (h : Size r m) (u : Slot → Deal → Prop)
    (hu : ∀ x, r x → Size (u x) k) :
    Size (fun w => ∃ x, r x ∧ ∃ v, u x v ∧ x::v = w) (m*k) := by
  exact Profiles.fiber h (fun x w => ∃ v, u x v ∧ x::v = w)
    (fun x hx => (hu x hx).image (List.cons x) (fun _ _ _ _ e => (List.cons.inj e).2))
    (by rintro x _ y _ _ ⟨_,_,rfl⟩ ⟨_,_,eq⟩; exact (List.cons.inj eq).1.symm)

theorem unrestricted : Unrestricted := by
  intro r m n
  induction n generalizing r m with
  | zero =>
    intro _
    apply (Size.single ([] : Deal)).transport
    intro w
    constructor
    · rintro rfl
      simp [draws]
    exact fun h => (List.length_eq_zero_iff.mp h.2.2).symm
  | succ n ih =>
    intro h
    have count := prepend h (fun a => draws (without r a) n)
      (fun _ ha => ih _ _ (less h ha))
    apply count.transport
    intro w
    constructor
    · rintro ⟨_,ha,_,hv,rfl⟩
      exact front.mpr ⟨ha,hv⟩
    intro ok
    cases w with
    | nil => have e := ok.2.2; contradiction
    | cons a w =>
      obtain ⟨ha,hw⟩ := front.mp ok
      exact ⟨a,ha,w,hw,rfl⟩

theorem prescribed : Prescribed := by
  intro r m c t n
  induction t generalizing r m with
  | nil =>
    intro h _ _
    simp only [List.map_nil,List.prod_nil,List.length_nil,Nat.sub_zero,Nat.one_mul]
    exact (unrestricted r m n h).transport (by intro w; simp [starts])
  | cons a t ih =>
    intro h nd hr
    obtain ⟨fresh,nt⟩ := List.nodup_cons.mp nd
    have step (s : Slot) (hs : label r a s) :
        Size (starts (without r s) t n) ((t.map c).prod * falling (m-1-t.length) n) := by
      apply ih _ _ (less h hs.1) nt
      intro b hb
      apply (hr b (.tail _ hb)).transport
      intro x
      constructor
      · rintro ⟨ok,lab⟩
        refine ⟨⟨ok,?_⟩,lab⟩
        intro same
        have eq : a = b := hs.2.symm.trans ((congrArg Prod.fst same).trans lab)
        exact fresh (eq.symm ▸ hb)
      exact fun h => ⟨h.1.1,h.2⟩
    have count := prepend (hr a (.head _)) (fun x => starts (without r x) t n) step
    rw [List.map_cons,List.prod_cons,Nat.mul_assoc,List.length_cons,Nat.add_comm t.length 1,←Nat.sub_sub]
    apply count.transport
    intro w
    constructor
    · rintro ⟨x,⟨hx,label⟩,v,⟨hv,eq⟩,rfl⟩
      refine ⟨?_,by simp [label,eq]⟩
      rw [List.length_cons,Nat.succ_add]
      exact front.mpr ⟨hx,hv⟩
    rintro ⟨ok,eq⟩
    rw [List.length_cons,Nat.succ_add] at ok
    cases w with
    | nil => have e := ok.2.2; contradiction
    | cons x w =>
      obtain ⟨hx,hw⟩ := front.mp ok
      simp only [List.length_cons,List.take_succ_cons,List.map_cons,List.cons.injEq] at eq
      exact ⟨x,⟨hx,eq.1⟩,w,⟨hw,eq.2⟩,rfl⟩

end Zodiac.Marginal.Coincidence
