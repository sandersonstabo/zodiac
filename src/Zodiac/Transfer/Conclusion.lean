import Zodiac.Transfer.Reading

namespace Zodiac.Transfer

open Rotation Overlap
open Inverse (atPos)
open Forward (Near fill change clean edits)
open Local (menu joins text headText)
open Grammar (Expr)

set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

variable {w u v t x y z : Word} {a b c : Char} {k : Key Char} {i j n : Nat} {d : Bool}
variable {q r : Expr} {s : String} {p : Slot} {g : Record}

theorem exactWhen (a : AllTested) : Exact := by
  intro i j l n w r k h
  obtain ⟨p,m,g,c,e⟩ := record l n
  have z := meet m (coordinates c) k
  rw [e,h] at z
  obtain ⟨d,t⟩ := leftBound z m
  have q := verified a r (same w) m z
  have y : slots.any (aligned w) = true := List.any_eq_true.mpr ⟨p,m,t⟩
  simp [solved,d,y] at q

theorem onlyWhen (a : AllTested) : Classification := by
  intro i j l n w x t k
  obtain ⟨p,m,g,c,e⟩ := record l n
  have eq := (included l n).2
  constructor
  · rintro ⟨r,h,j⟩
    rw [← e] at h j
    obtain ⟨s,u,v⟩ := classifyRecord a m c t r h j
    rw [s] at u j
    exact ⟨eq.mp (e.symm.trans s),v,u,j⟩
  · rintro ⟨f,rfl,r,u⟩
    unfold survives
    rw [eq.mpr f]
    exact ⟨Survivor.attained.2.2.1, r.symm ▸ Survivor.attained.2.2.2.1,u⟩

theorem allWhen (a : AllTested) : Complete := by
  intro i j l n w x t k
  rw [onlyWhen a i j l n w x t k]
  constructor
  · rintro ⟨q,f,e,r,u⟩
    exact ⟨f,e,Survivor.necessary ⟨q,r,x,t,u⟩⟩
  · rintro ⟨f,e,v,b⟩
    obtain ⟨q,r,_,s,y,_⟩ := Survivor.sufficient v b
    refine ⟨q,f,e,r,?_⟩
    simp only [Survivor.readings,List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl
    · exact s
    exact y

end Zodiac.Transfer
