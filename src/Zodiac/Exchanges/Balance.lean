import Zodiac.Exchanges.Transfer

namespace Zodiac.Exchanges

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}
open Alternatives

variable {z : Word} {m : Shape}

abbrev Triple := Word × Word × Word

def belongs (ext : Bool) (m : Shape) (r : Nat) (a b : Char) (p : Triple) :=
  twoReadings ext p.1 p.2.1 p.2.2 ∧ has p.2.1 m ∧ has p.2.2 m ∧ change p.2.1 p.2.2 r ∧
    atPos p.2.1 r = a ∧ atPos p.2.2 r = b

def exchange (r t : Nat) (p : Triple) : Triple := (p.1,move r t p.2.1,move r t p.2.2)

def Reversible : Prop :=
  ∀ ext m r t a b, m ∈ Alternatives.close → r ∈ slots m → t ∈ slots m →
    ∀ p, belongs ext m r a b p →
      belongs ext m t a b (exchange r t p) ∧ exchange t r (exchange r t p) = p

def Balance : Prop :=
  ∀ ext m r t a b n, m ∈ Alternatives.close → r ∈ slots m → t ∈ slots m →
    (Size (belongs ext m r a b) n ↔ Size (belongs ext m t a b) n)

theorem reversible : Reversible := by
  rintro ext m r t a b mem hr ht ⟨x,y,z⟩ ⟨h,first,last,one,e,f⟩
  have g := table m mem r hr t ht
  obtain ⟨earlyFit,earlyWords⟩ := transfer g h.1 first (.inl rfl) (monotone (pad:=false)).1.2
  obtain ⟨lateFit,lateWords⟩ := transfer g h.2 last (.inr rfl) (monotone (pad:=false)).2.1.2
  obtain ⟨cy,cz⟩ := eachSide h
  obtain ⟨d,p,q⟩ := relocated one g.2.1
  refine ⟨⟨⟨earlyFit,lateFit⟩,earlyWords,lateWords,d,p.trans e,q.trans f⟩,?_⟩
  simp only [exchange,back y cy.1.1 g.1 g.2.1,back z cz.1.1 g.1 g.2.1]

theorem sizeTransfer {α : Type} {P Q : α → Prop} {f g : α → α}
    (d : ∀ i, P i → Q (f i) ∧ g (f i) = i)
    (e : ∀ j, Q j → P (g j) ∧ f (g j) = j)
    (h : Size P n) : Size Q n := by
  obtain ⟨w,nd,len,membership⟩ := h
  refine ⟨w.map f,ndMap nd ?_,(List.length_map f).trans len,?_⟩
  · intro i hi j hj eq
    have a := (d i ((membership i).mp hi)).2
    have b := (d j ((membership j).mp hj)).2
    exact a.symm.trans ((congrArg g eq).trans b)
  intro j
  constructor
  · intro yes
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp yes
    exact (d i ((membership i).mp hi)).1
  intro yes
  exact List.mem_map.mpr ⟨g j,(membership _).mpr (e j yes).1,(e j yes).2⟩

theorem balance : Balance := by
  intro ext m r t a b n mem hr ht
  have go := reversible ext m r t a b mem hr ht
  have ret := reversible ext m t r a b mem ht hr
  exact ⟨sizeTransfer go ret,sizeTransfer ret go⟩

end Zodiac.Exchanges
