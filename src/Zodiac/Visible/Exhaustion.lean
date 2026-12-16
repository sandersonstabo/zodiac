import Zodiac.Visible.Statements

namespace Zodiac.Visible

open Rotation

set_option maxRecDepth 8192

variable {w v : Word} {x y z : Char} {k : Key Char} {a b : Triple}

theorem mapped {α β : Type} {s : List α} (hs : s.Nodup) {f : α → β}
    (hf : ∀ {i j}, f i = f j → i = j) : (s.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact hs.imp fun h eq => h (hf eq)

theorem productSize {α β : Type} (s : List α) (t : List β) :
    (grid s t).length = s.length * t.length := by
  induction s with
  | nil => simp [grid]
  | cons a l ih =>
    change ((t.map (Prod.mk a)) ++ grid l t).length = (a :: l).length * _
    simp [ih, Nat.add_mul, Nat.add_comm]

theorem productMember {α β : Type} {s : List α} {t : List β} {a : α} {b : β} :
    (a,b) ∈ grid s t ↔ a ∈ s ∧ b ∈ t := by
  simp [grid, List.mem_flatMap]

theorem productOnce {α β : Type} {s : List α} {t : List β} (hs : s.Nodup) (ht : t.Nodup) :
    (grid s t).Nodup := by
  induction s with
  | nil => simp [grid]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hs
    apply List.nodup_append.mpr
    refine ⟨mapped ht (fun h => congrArg Prod.snd h), ih hl, ?_⟩
    rintro u hu v hv rfl
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hu
    exact ha (productMember.mp hv).1

theorem different (d : present w x y z)
    (h : w.map (partialAt k x y z a) = w.map (partialAt k x y z b)) : a = b := by
  obtain ⟨hx,hy,hz,xy,xz,yz⟩ := d
  have one := List.map_inj_left.mp h x hx
  have two := List.map_inj_left.mp h y hy
  have three := List.map_inj_left.mp h z hz
  simp only [partialAt, ite_eq_right (Ne.symm xy), ite_eq_right (Ne.symm xz),
    ite_eq_right (Ne.symm yz)] at one two three
  exact Prod.ext one (Prod.ext two three)

theorem membership (d : present w x y z) :
    v ∈ choices w x y z k ↔ ∃ h, allowed w x y z k h ∧ w.map h = v := by
  obtain ⟨hx,hy,hz,_,_,_⟩ := d
  constructor
  · intro h
    obtain ⟨⟨u,m,n⟩,ha,rfl⟩ := List.mem_map.mp h
    obtain ⟨hu,hm,hn⟩ := (show u ∈ letters ∧ m ∈ letters ∧ n ∈ letters by
      simpa only [assignments,productMember] using ha)
    refine ⟨_,?_,rfl⟩
    intro c _
    by_cases cx : c = x
    · simp [partialAt,cx,hu]
    by_cases cy : c = y
    · simp [partialAt,cy,cy ▸ cx,hm]
    by_cases cz : c = z
    · simp [partialAt,cz,cz ▸ cx,cz ▸ cy,hn]
    simp [partialAt,cx,cy,cz]
  · rintro ⟨h,ok,rfl⟩
    apply List.mem_map.mpr
    refine ⟨(h x,h y,h z),?_,?_⟩
    · simp only [assignments, productMember]
      exact ⟨by simpa using ok x hx, by simpa using ok y hy, by simpa using ok z hz⟩
    refine List.map_inj_left.mpr ?_
    intro c hc
    unfold partialAt
    split
    · subst c; rfl
    split
    · subst c; rfl
    split
    · subst c; rfl
    have he := ok c hc
    simp_all

theorem exhaustion : Exhaustion := by
  intro w x y z d k
  have hd : letters.Nodup := by decide +kernel
  refine ⟨?_,mapped (productOnce hd (productOnce hd hd)) (different d),fun _ => membership d⟩
  have len : letters.length = 26 := by decide +kernel
  simp [choices, assignments, productSize, len]

theorem short : Short := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,exhaustion _ _ _ _ ?_⟩
  unfold present
  decide +kernel

end Zodiac.Visible
