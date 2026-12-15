import Zodiac.Framed.Sizes
import Zodiac.Counting.Size

namespace Zodiac.Framed

open Rotation Partial Counting

structure Choices where
  n : Word
  e : Char → Word
  z : Word
  k : Char → Word

namespace Choices

def Valid (d : Choices) :=
  d.n.Nodup ∧ (∀ n, (d.e n).Nodup) ∧ d.z.Nodup ∧ (∀ e, (d.k e).Nodup)

def Admits (d : Choices) (w : Framed.Reading) :=
  w.n ∈ d.n ∧ w.e ∈ d.e w.n ∧ w.z ∈ d.z ∧ w.k ∈ d.k w.e

def count (d : Choices) :=
  (d.n.map fun n => ((d.e n).map fun e => d.z.length * (d.k e).length).sum).sum

theorem size (d : Choices) (valid : d.Valid) : Size d.Admits d.count := by
  obtain ⟨nd,ed,zd,kd⟩ := valid
  let T (n e z : Char) (w : Framed.Reading) := w.n = n ∧ w.e = e ∧ w.z = z ∧ w.k ∈ d.k e
  have bound (n e z : Char) : Size (T n e z) (d.k e).length := by
    let f (k : Char) : Framed.Reading := ⟨e,n,z,k⟩
    have inj : ∀ a ∈ d.k e, ∀ b ∈ d.k e, f a = f b → a = b :=
      fun _ _ _ _ eq => congrArg Framed.Reading.k eq
    refine ⟨_,ndMap (kd e) inj,List.length_map f,?_⟩
    intro w
    cases w
    simp [f,T]
    grind
  let U (n e : Char) (w : Framed.Reading) := ∃ z ∈ d.z, T n e z w
  have us (n e : Char) : Size (U n e) (d.z.length * (d.k e).length) := by
    apply Size.constant zd (T n e) (fun z _ => bound n e z)
    exact fun _ _ _ _ _ h g => h.2.2.1.symm.trans g.2.2.1
  let V (n : Char) (w : Framed.Reading) := ∃ e ∈ d.e n, U n e w
  have vs (n : Char) : Size (V n) (((d.e n).map fun e => d.z.length * (d.k e).length).sum) := by
    apply Size.sum (ed n) (U n) _ (fun e _ => us n e)
    rintro _ _ _ _ _ ⟨_,_,h⟩ ⟨_,_,g⟩
    exact h.2.1.symm.trans g.2.1
  have total := Size.sum nd V (fun n => ((d.e n).map fun e => d.z.length * (d.k e).length).sum)
    (fun n _ => vs n) (by
      rintro _ _ _ _ _ ⟨_,_,_,_,h⟩ ⟨_,_,_,_,g⟩
      exact h.1.symm.trans g.1)
  refine total.transport ?_
  intro w
  simp [U,V,T,Admits]
  grind

end Choices

end Zodiac.Framed
