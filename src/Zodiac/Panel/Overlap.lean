import Zodiac.Panel.Swap
import Zodiac.Panel.Filter

namespace Zodiac.Panel

open Rotation Covering Counting Catalog

def common (b c : Menu) : Menu :=
  ⟨retain b.a c.a, retain b.e c.e, retain b.n c.n, retain b.z c.z,
    retain b.k c.k, retain b.m c.m, retain b.hook c.hook⟩

def sharedCount (r : Rule) := (centers.map fun c => volume (common r.2 c.2)).sum

def gain (r : Rule) := volume r.2 - sharedCount r

def mainCount := (centers.map (volume ∘ Prod.snd)).sum
def extraCount := (arms.map gain).sum

def Central (w : Word) := ∃ c ∈ centers, Text c.2 w

def Remaining (p : Rule) (w : Word) := Text p.2 w ∧ ¬Central w

set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

theorem ordered : centers.Nodup ∧ arms.Nodup := by decide +kernel

theorem regular : ∀ r ∈ table, Clean r.2 ∧ Stable r.2 := by decide +kernel

theorem paired : ∀ r ∈ arms, ∀ c ∈ centers, Clean (common r.2 c.2) ∧ Stable (common r.2 c.2) :=
  by decide +kernel

theorem amounts : mainCount = 22932742144 ∧ extraCount = 90569064 := by decide +kernel

theorem inBoth (k : Key Char) (b c : Menu) :
    InRow (common b c) k ↔ InRow b k ∧ InRow c k := by
  simp only [InRow,fit_iff,common,keep]
  grind

theorem transfer {b : Menu} {k j : Key Char} (same : z13.map k = z13.map j) (ok : InRow b k) :
    InRow b j := by
  have eq (i : Char) (h : i ∈ inner) : k i = j i := List.map_inj_left.mp same i (domain.1 h)
  constructor
  · obtain ⟨a,n,e,m,z,t,h⟩ := ok.1
    have rest : "AENzKM[".toList ⊆ inner := by decide +kernel
    refine ⟨fun i hi => ?_,?_⟩
    · rw [← eq i (rest hi),← eq '0' (by decide +kernel)]
      exact a i hi
    rw [← eq 'A' (by decide +kernel),← eq 'N' (by decide +kernel),
      ← eq 'E' (by decide +kernel),← eq 'M' (by decide +kernel),← eq 'z' (by decide +kernel),
      ← eq 'K' (by decide +kernel),← eq '[' (by decide +kernel)]
    exact ⟨n,e,m,z,t,h⟩
  intro i hi
  rw [← eq i hi]
  exact ok.2 i hi

theorem overlap (b c : Menu) (w : Word) :
    Text (common b c) w ↔ Text b w ∧ Text c w := by
  constructor
  · rintro ⟨k,h,rfl⟩
    obtain ⟨x,y⟩ := (inBoth _ _ _).mp h
    exact ⟨⟨k,x,rfl⟩,⟨k,y,rfl⟩⟩
  rintro ⟨⟨k,x,rfl⟩,⟨j,y,eq⟩⟩
  exact ⟨k,(inBoth _ _ _).mpr ⟨x,transfer eq y⟩,rfl⟩

theorem distinctText {rs : List Rule} (set : rs ∈ [centers,arms])
    {a b : Rule} (ha : a ∈ rs) (hb : b ∈ rs) {w : Word}
    (h : Text a.2 w) (j : Text b.2 w) : a = b := by
  obtain ⟨k,ok,rfl⟩ := h
  obtain ⟨l,other,eq⟩ := j
  exact separated _ set k _ ha _ hb ok.2 (transfer eq other).2

theorem measure {r : Rule} (hr : r ∈ table) : Size (Text r.2) (volume r.2) :=
  measured (regular _ hr).1 (regular _ hr).2

theorem major : Size Central mainCount :=
  Size.sum ordered.1 (fun c => Text c.2) (volume ∘ Prod.snd)
    (fun _ h => measure (List.mem_append_left _ h))
    (fun _ a _ b _ => distinctText (by simp) a b)

theorem perArm {r : Rule} (hr : r ∈ arms) : Size (Remaining r) (gain r) := by
  have sizes := Size.sum ordered.1 (fun c w => Text r.2 w ∧ Text c.2 w)
    (fun c => volume (common r.2 c.2))
    (fun c hc => (measured (paired _ hr _ hc).1 (paired _ hr _ hc).2).transport (overlap _ _))
    (fun _ a _ b _ p q => distinctText (by simp) a b p.2 q.2)
  have size := (measure (r := r) (List.mem_append_right _ hr)).diff sizes (by
    rintro _ ⟨_,_,h,_⟩
    exact h)
  apply size.transport
  simp only [Remaining,Central]
  grind

theorem minor : Size (fun w => ∃ r ∈ arms, Remaining r w) extraCount :=
  Size.sum ordered.2 Remaining gain (fun _ => perArm)
    (fun _ a _ b _ p q => distinctText (by simp) a b p.1 q.1)

end Zodiac.Panel
