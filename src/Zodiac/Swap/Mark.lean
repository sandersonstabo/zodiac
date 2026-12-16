import Zodiac.Swap.Criterion

namespace Zodiac.Swap

open Rotation Orders Counting Panel

def candidates (b : Menu) : Word := b.n.filter fun n => b.k.contains n && b.hook.contains n

def endAt (b : Menu) (n m : Char) :=
  Place (b.a.erase n) (Place ((b.e.erase n).erase m) (Place ((b.z.erase n).erase m)
    (fun s => [] = s)))

def body (b : Menu) := Pick (candidates b) fun n => Pick (b.m.erase n) (endAt b n)

def tally (b : Menu) (n m : Char) :=
  (b.a.erase n).length * (((b.e.erase n).erase m).length * ((b.z.erase n).erase m).length)

def magnitude (b : Menu) :=
  ((candidates b).map fun n => ((b.m.erase n).map (tally b n)).sum).sum

def charge (b : Menu) := outer.length * magnitude (fresh b)

def minimal : Word := ['0','N','M','A','E','z']

def portion (P : Key Char → Prop) (c : Char) :=
  Draw minimal (fun k => k '0' = c ∧ P k ∧ collision k)

variable {b : Menu} {P : Key Char → Prop}

theorem bodySize (h : Clean b) : Size (body b) (magnitude b) := by
  obtain ⟨a,e,n,z,_,m,_⟩ := h
  apply pick (n.filter _)
  intro i _
  apply pick (m.erase _)
  intro j _
  have q := place (a.erase i) (place ((e.erase i).erase j)
    (place ((z.erase i).erase j) (Size.single ([] : Word))))
  rw [Nat.mul_one] at q
  exact q

theorem append_iff (xs : Word) (T : Char → Word → Prop) (x : Char) (w : Word) :
    Pick xs T (x :: w) ↔ x ∈ xs ∧ T x w := by simp [Pick]

theorem prepare (h : Clean b) (n m a e z : Char) :
    body b [n,m,a,e,z] ↔ Match b n m a e n z n := by
  obtain ⟨_,_,_,hd,kd,md,_⟩ := h
  simp only [body,endAt,candidates,List.mem_filter,Bool.and_eq_true,List.contains_iff_mem,
    append_iff,Place,Match,kd.mem_erase_iff,md.mem_erase_iff,(hd.erase _).mem_erase_iff,
    hd.mem_erase_iff]
  grind

theorem extract (b : Menu) (w : Word) (h : body b w) :
    ∃ n m a e z, w = [n,m,a,e,z] := by
  obtain ⟨n,_,_,⟨m,_,_,⟨a,_,_,⟨e,_,_,⟨z,_,_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  exact ⟨n,m,a,e,z,rfl⟩

theorem initial (d : Clean b) :
    Size (portion (InRow b) 'B') (magnitude (fresh b)) := by
  apply (attach 'B' (bodySize (cleaning d))).transport
  intro w
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨n,m,a,e,z,rfl⟩ := extract _ _ hv
    let k := assign n m a e n z n
    exact ⟨k,⟨rfl,(lift_iff d (f := k) rfl).mpr ((prepare (cleaning d) _ _ _ _ _).mp hv),
      rfl,rfl⟩,rfl⟩
  rintro ⟨k,⟨eq,ok,hook,key⟩,rfl⟩
  refine ⟨[k 'N',k 'M',k 'A',k 'E',k 'z'],(prepare (cleaning d) _ _ _ _ _).mpr ?_,?_⟩
  · have needed := (lift_iff d eq).mp ok
    rwa [← hook,← key] at needed
  simp [minimal,eq]

end Zodiac.Swap
