import Zodiac.Freedom.Counts
import Zodiac.Freedom.Families

namespace Zodiac.Freedom

open Misprint

theorem index (n : Nat) : ∃ digits : Fin (20^n) → Fin n → Fin 20,
    ∀ a b, digits a = digits b → a = b := by
  induction n with
  | zero =>
    refine ⟨fun _ => Fin.elim0, fun a b _ => Fin.ext ?_⟩
    have one := a.isLt
    have two := b.isLt
    simp at one two
    omega
  | succ n ih =>
    obtain ⟨digits,inj⟩ := ih
    let lower (v : Fin (20^(n+1))) : Fin 20 := ⟨v.val%20,Nat.mod_lt _ (by decide)⟩
    let upper (v : Fin (20^(n+1))) : Fin (20^n) :=
      ⟨v.val/20,(Nat.div_lt_iff_lt_mul (by decide : 0 < 20)).mpr (by rw [← Nat.pow_succ];exact v.isLt)⟩
    refine ⟨fun v => Fin.cases (lower v) (digits (upper v)),?_⟩
    intro a b eq
    have lo : lower a = lower b := by simpa using congrFun eq 0
    have hi : upper a = upper b := by
      apply inj
      funext i
      simpa using congrFun eq i.succ
    have u : a.val/20 = b.val/20 := congrArg Fin.val hi
    have v : a.val%20 = b.val%20 := congrArg Fin.val lo
    exact Fin.ext (by omega)

theorem fromFamily {p : Placement} {n : Nat} {extra : Copy → Key Char → Prop}
    (h : Family p n 20 extra) : AtLeast p (20^n) extra := by
  obtain ⟨f,keys,ok,unique⟩ := h
  obtain ⟨digits,inj⟩ := index n
  exact ⟨f,fun v => keys (digits v),fun v => ok _,
    fun a b same => inj a b (unique _ _ same)⟩

theorem lower : Lower := fun p hp => fromFamily (many p hp)

theorem phrases : Phrases := fun r hr => fromFamily (manyPhrases r hr)

end Zodiac.Freedom
