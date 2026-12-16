import Zodiac.Competition.Statements
import Zodiac.Counting.Size

namespace Zodiac.Competition

open Counting

structure Counts where
  zero : Nat
  one : Nat
  two : Nat

def Counts.times (a b : Counts) : Counts :=
  ⟨a.zero*b.zero,a.zero*b.one + a.one*b.zero,a.zero*b.two + a.one*b.one + a.two*b.zero⟩

def Counts.total (a : Counts) := a.zero + a.one + a.two

structure Graded (α : Type) where
  valid : α → Prop
  cost : α → Nat

variable {α β : Type}

def Graded.grade (a : Graded α) (n : Nat) (x : α) := a.valid x ∧ a.cost x = n

def Graded.reach (a : Graded α) (n : Nat) (x : α) := a.valid x ∧ a.cost x ≤ n

def Graded.summary (a : Graded α) (q : Counts) :=
  Size (a.grade 0) q.zero ∧ Size (a.grade 1) q.one ∧ Size (a.grade 2) q.two

def Graded.join (a : Graded α) (b : α → Graded β) : Graded (α × β) :=
  ⟨fun p => a.valid p.1 ∧ (b p.1).valid p.2,fun p => a.cost p.1 + (b p.1).cost p.2⟩

def Graded.prod (a : Graded α) (b : Graded β) := a.join (fun _ => b)

variable {a : Graded α} {b : α → Graded β} {q u : Counts}

def link (a : Graded α) (b : α → Graded β) (i j : Nat) (p : α × β) :=
  a.grade i p.1 ∧ (b p.1).grade j p.2

theorem fiber {i j h k : Nat} (hi : Size (a.grade i) h)
    (hj : ∀ x, a.valid x → Size ((b x).grade j) k) :
    Size (link a b i j) (h*k) := by
  obtain ⟨xs,nd,rfl,iff⟩ := hi
  let part (x : α) (p : α × β) := p.1 = x ∧ (b x).grade j p.2
  have each (x : α) (hx : x ∈ xs) : Size (part x) k := by
    have z := (hj x ((iff x).mp hx).1).image (fun y => (x,y))
      (by intro p _ q _; simp)
    apply z.transport
    rintro ⟨u,v⟩
    simp [part,eq_comm]
    exact and_comm
  have all := Size.constant nd part each (by
    intro x _ y _ p hx hy
    exact hx.1.symm.trans hy.1)
  apply all.transport
  intro p
  constructor
  · rintro ⟨x,hx,eq,ok⟩
    subst x
    exact ⟨(iff _).mp hx,ok⟩
  exact fun h => ⟨_,(iff _).mpr h.1,rfl,h.2⟩

theorem combine (ha : a.summary q) (hb : ∀ x, a.valid x → (b x).summary u) :
    (a.join b).summary (q.times u) := by
  have zero := fiber ha.1 (fun x hx => (hb x hx).1)
  have one := (fiber ha.1 (fun x hx => (hb x hx).2.1)).union
    (fiber ha.2.1 (fun x hx => (hb x hx).1)) (by
      intro p x y
      exact Nat.zero_ne_one (x.1.2.symm.trans y.1.2))
  have two := ((fiber ha.1 (fun x hx => (hb x hx).2.2)).union
    (fiber ha.2.1 (fun x hx => (hb x hx).2.1)) (by
      intro p x y
      exact Nat.zero_ne_one (x.1.2.symm.trans y.1.2))).union
    (fiber ha.2.2 (fun x hx => (hb x hx).1)) (by
      intro p x y
      simp only [link,Graded.grade] at x y
      omega)
  refine ⟨zero.transport ?_,one.transport ?_,two.transport ?_⟩ <;>
    intro p <;> simp only [link,Graded.grade,Graded.join] <;> grind

theorem together {t : Graded β} (ha : a.summary q) (hb : t.summary u) :
    (a.prod t).summary (q.times u) := combine ha (fun _ _ => hb)

theorem reach (h : a.summary q) :
    Size (a.reach 0) q.zero ∧ Size (a.reach 1) (q.zero+q.one) ∧ Size (a.reach 2) q.total := by
  have one := h.1.union h.2.1 (by
    intro p x y
    exact Nat.zero_ne_one (x.2.symm.trans y.2))
  have two := one.union h.2.2 (by
    intro p x y
    simp only [Graded.grade] at x y
    omega)
  refine ⟨h.1.transport ?_,one.transport ?_,two.transport ?_⟩ <;>
    intro p <;> simp only [Graded.grade,Graded.reach] <;> grind

end Zodiac.Competition
