import Zodiac.Swap.Balance

namespace Zodiac.Swap

open Rotation Counting Panel

inductive Section
  | lost
  | held
  deriving DecidableEq

def range : Section → Menu → Menu
  | .lost, b => b
  | .held, b => balance b

def check : Section → Key Char → Prop
  | .lost, k => collision k
  | .held, k => ¬collision k

def size : Section → Menu → Nat
  | .lost, b => charge b
  | .held, b => volume b - charge b

def part (v : Section) (b : Menu) := Draw z13 (fun k => InRow b k ∧ check v k)

def tag (v : Section) (r : Rule) := part v (range v r.2)

def amount (v : Section) (r : Rule) := size v (range v r.2)

def pairedMenu (v : Section) (r c : Rule) :=
  common (range v r.2) (range v c.2)

def gain (v : Section) (r : Rule) :=
  amount v r - (centers.map fun c => size v (pairedMenu v r c)).sum

def net (v : Section) := (centers.map (amount v)).sum + (arms.map (gain v)).sum

def central (v : Section) (w : Word) := ∃ r ∈ centers, tag v r w

def additional (v : Section) (r : Rule) (w : Word) := tag v r w ∧ ¬central v w

def into (v : Section) (w : Word) := ∃ r ∈ table, tag v r w

variable {b : Menu} {v : Section} {r c : Rule} {k j : Key Char} {w : Word}

theorem checkSame (h : z13.map k = z13.map j) (v : Section) : check v k ↔ check v j := by
  have e := List.map_inj_left.mp h
  cases v <;> simp only [check,collision,e _ (by decide +kernel : 'N' ∈ z13),
    e _ (by decide +kernel : '[' ∈ z13),e _ (by decide +kernel : 'K' ∈ z13)]

theorem amountSize (d : Clean b) (s : Stable b) (v : Section) : Size (part v b) (size v b) := by
  cases v
  · exact each d s
  have result := (measured d s).diff (each d s) (by
    rintro _ ⟨k,⟨inRow,_⟩,rfl⟩
    exact ⟨k,inRow,rfl⟩)
  apply result.transport
  intro w
  constructor
  · rintro ⟨⟨k,inRow,rfl⟩,h⟩
    exact ⟨k,⟨inRow,fun bad => h ⟨k,⟨inRow,bad⟩,rfl⟩⟩,rfl⟩
  rintro ⟨k,⟨inRow,ok⟩,rfl⟩
  refine ⟨⟨k,inRow,rfl⟩,?_⟩
  rintro ⟨j,⟨_,bad⟩,eq⟩
  exact (checkSame eq .held).mpr ok bad

theorem pairEq (v : Section) (r c : Rule) (w : Word) :
    part v (pairedMenu v r c) w ↔ tag v r w ∧ tag v c w := by
  constructor
  · rintro ⟨k,⟨inRow,ok⟩,rfl⟩
    obtain ⟨a,b⟩ := (inBoth _ _ _).mp inRow
    exact ⟨⟨k,⟨a,ok⟩,rfl⟩,⟨k,⟨b,ok⟩,rfl⟩⟩
  rintro ⟨⟨k,⟨a,ok⟩,rfl⟩,j,⟨b,_⟩,eq⟩
  exact ⟨k,⟨(inBoth _ _ _).mpr ⟨a,transfer eq b⟩,ok⟩,rfl⟩

theorem narrow (h : tag v r w) : Text r.2 w := by
  obtain ⟨k,⟨a,_⟩,rfl⟩ := h
  refine ⟨k,?_ ,rfl⟩
  cases v
  · exact a
  exact ⟨a.1,((fitted k r.2).mp a.2).1⟩

theorem separateTag {rs : List Rule} (h : rs ∈ [centers,arms]) (hr : r ∈ rs) (hc : c ∈ rs)
    (a : tag v r w) (b : tag v c w) : r = c :=
  distinctText h hr hc (narrow a) (narrow b)

set_option maxHeartbeats 50000000
set_option maxRecDepth 8192

theorem safe : ∀ v ∈ [Section.lost,.held], ∀ r ∈ table,
    Clean (range v r.2) ∧ Stable (range v r.2) := by decide +kernel

theorem combined : ∀ v ∈ [Section.lost,.held], ∀ r ∈ arms, ∀ c ∈ centers,
    Clean (pairedMenu v r c) ∧ Stable (pairedMenu v r c) := by decide +kernel

theorem known (v : Section) : v ∈ [.lost,.held] := by cases v <;> simp

theorem single (v : Section) (hr : r ∈ table) : Size (tag v r) (amount v r) :=
  amountSize (safe _ (known v) r hr).1 (safe _ (known v) r hr).2 v

theorem extra (v : Section) (hr : r ∈ arms) : Size (additional v r) (gain v r) := by
  have overlap := Size.sum ordered.1 (fun c w => tag v r w ∧ tag v c w)
    (fun c => size v (pairedMenu v r c))
    (fun c hc => (amountSize (combined _ (known v) _ hr _ hc).1
      (combined _ (known v) _ hr _ hc).2 v).transport (pairEq v r c))
    (fun _ a _ b _ p q => separateTag (by simp) a b p.2 q.2)
  have all := (single v (r := r) (List.mem_append_right _ hr)).diff overlap (by
    rintro _ ⟨_,_,h,_⟩
    exact h)
  apply all.transport
  simp only [additional,central]
  grind

theorem allParts (v : Section) : Size (into v) (net v) := by
  have left := Size.sum ordered.1 (tag v) (amount v)
    (fun _ h => single v (List.mem_append_left _ h)) (fun _ a _ b _ => separateTag (by simp) a b)
  have right := Size.sum ordered.2 (additional v) (gain v) (fun _ => extra v)
    (fun _ a _ b _ p q => separateTag (by simp) a b p.1 q.1)
  apply (left.union right (by rintro _ h ⟨_,_,_,no⟩; exact no h)).transport
  intro w
  simp only [into,additional,central,table,List.mem_append]
  grind

end Zodiac.Swap
