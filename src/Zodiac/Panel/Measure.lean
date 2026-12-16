import Zodiac.Panel.Words

namespace Zodiac.Panel

open Rotation Covering Counting

def fresh (b : Menu) : Menu :=
  ⟨b.a.erase 'B',b.e.erase 'B',b.n.erase 'B',b.z.erase 'B',
    b.k.erase 'B',b.m.erase 'B',b.hook.erase 'B'⟩

def Clean (b : Menu) :=
  b.a.Nodup ∧ b.e.Nodup ∧ b.n.Nodup ∧ b.z.Nodup ∧
    b.k.Nodup ∧ b.m.Nodup ∧ b.hook.Nodup

instance (b : Menu) : Decidable (Clean b) := by unfold Clean; infer_instance

def optionsAt (b : Menu) (n m : Char) :=
  Place (b.a.erase n) (Place ((b.e.erase n).erase m)
    (Place (b.k.erase m) (LegalEnd (b.z.erase m) b.hook n m)))

def suffixCount (b : Menu) (n m : Char) :=
  (b.a.erase n).length * (((b.e.erase n).erase m).length *
    ((b.k.erase m).length * pairs (b.z.erase m) b.hook n m))

def choices (b : Menu) :=
  Pick b.n (fun n => Pick b.m (optionsAt b n))

def pieces (b : Menu) :=
  (b.n.map (fun n => (b.m.map (suffixCount b n)).sum)).sum

def volume (b : Menu) := outer.length * pieces (fresh b)

def InRow (b : Menu) (k : Key Char) := Distinct k ∧ Fits k b

def Text (b : Menu) := Draw z13 (InRow b)

def order := ['0','N','M','A','E','K','z','[']

def Hold (b : Menu) (x : Char) := Draw order (fun k => k '0' = x ∧ InRow b k)

theorem cellSize {b : Menu} (h : Clean b) (n m : Char) :
    Size (optionsAt b n m) (suffixCount b n m) := by
  obtain ⟨a,e,_,z,k,_,o⟩ := h
  exact place (a.erase _) (place ((e.erase _).erase _) (place (k.erase _) (ending (z.erase _) o _ _)))

theorem bodySize {b : Menu} (h : Clean b) : Size (choices b) (pieces b) :=
  pick h.2.2.1 _ _ (fun n _ => pick h.2.2.2.2.2.1 _ _ (fun m _ => cellSize h n m))

theorem cleaning {b : Menu} (h : Clean b) : Clean (fresh b) := by
  obtain ⟨a,e,n,z,k,m,t⟩ := h
  exact ⟨a.erase _,e.erase _,n.erase _,z.erase _,k.erase _,m.erase _,t.erase _⟩

def Match (b : Menu) (n m a e k z t : Char) :=
  n ∈ b.n ∧ m ∈ b.m ∧ a ∈ b.a.erase n ∧ e ∈ (b.e.erase n).erase m ∧
  k ∈ b.k.erase m ∧ z ∈ b.z.erase m ∧ t ∈ b.hook ∧ (n = m ∨ z = n → t ≠ n)

theorem unpack (b : Menu) (w : Word) :
    choices b w ↔ ∃ n m a e k z t, Match b n m a e k z t ∧ [n,m,a,e,k,z,t] = w := by
  unfold choices Pick optionsAt Place Pick LegalEnd Match
  constructor
  · rintro ⟨n,hn,_,⟨m,hm,_,⟨a,ha,_,⟨e,he,_,⟨k,hk,_,⟨z,hz,t,ht,last,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    exact ⟨n,m,a,e,k,z,t,⟨hn,hm,ha,he,hk,hz,ht,last⟩,rfl⟩
  rintro ⟨n,m,a,e,k,z,t,⟨hn,hm,ha,he,hk,hz,ht,last⟩,rfl⟩
  exact ⟨n,hn,_,⟨m,hm,_,⟨a,ha,_,⟨e,he,_,⟨k,hk,_,⟨z,hz,t,ht,last,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩

theorem fit_iff (b : Menu) (f : Key Char) :
    Fits f b ↔ f 'A' ∈ b.a ∧ f 'E' ∈ b.e ∧ f 'N' ∈ b.n ∧ f 'z' ∈ b.z ∧
      f '0' ∈ outer ∧ f 'K' ∈ b.k ∧ f 'M' ∈ b.m ∧ f '[' ∈ b.hook := by
  change (∀ s ∈ ['A','E','N','z','0','K','M','['], f s ∈ b.get s) ↔ _
  simp
  rfl

theorem lift_iff {b : Menu} (good : Clean b) {f : Key Char} (fixed : f '0' = 'B') :
    InRow b f ↔ Match (fresh b) (f 'N') (f 'M') (f 'A') (f 'E') (f 'K') (f 'z') (f '[') := by
  have here : 'B' ∈ outer := by decide +kernel
  obtain ⟨a,e,n,z,k,m,t⟩ := good
  simp only [InRow,Distinct,fit_iff,Match,fresh,fixed,here,
    (a.erase _).mem_erase_iff,((e.erase _).erase _).mem_erase_iff,(e.erase _).mem_erase_iff,
    (k.erase _).mem_erase_iff,(z.erase _).mem_erase_iff,n.mem_erase_iff,m.mem_erase_iff,
    a.mem_erase_iff,e.mem_erase_iff,k.mem_erase_iff,z.mem_erase_iff,t.mem_erase_iff]
  have names : "AENzKM[".toList = ['A','E','N','z','K','M','['] := rfl
  simp only [names,List.forall_mem_cons]
  grind

end Zodiac.Panel
