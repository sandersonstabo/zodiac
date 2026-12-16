import Zodiac.Diagnosis.Robust

namespace Zodiac.Diagnosis

open Rotation Controls Overlap

set_option maxRecDepth 32768
set_option maxHeartbeats 108000000
set_option synthInstance.maxSize 2048

variable {α : Type} [DecidableEq α] {k : Key α} {u v w x y z : Word} {i j n : Nat} {a b c : Char}

def doublet (k : Key Char) (x y : Word) (a b : Char) :=
  a ≠ b ∧ k a = k b ∧ b ∈ x ++ y ∧ List.IsInfix [a,a] (retain [a,b] y)

instance (k : Key Char) (x y : Word) (a b : Char) : Decidable (doublet k x y a b) := by
  unfold doublet
  infer_instance

def fork (k : Key Char) (x y : Word) :=
  k 'G' = k 'S' ∧ k 'G' = k '8' ∧
  retain "GS8".toList x = ['G','S'] ∧ retain "GS8".toList y = ['G','8']

def reverseFork (k : Key Char) (x y : Word) :=
  k 'l' = k 'O' ∧ k 'l' = k 'K' ∧
  retain "lOK".toList x = ['l','O'] ∧ retain "lOK".toList y = ['K','O','l']

def conflict (k : Key Char) (x y : Word) :=
  doublet k x y 'k' '9' ∨ doublet k x y '9' 'k' ∨ doublet k x y 'M' '^' ∨
  fork k x y ∨ reverseFork k x y

instance (k : Key Char) (x y : Word) : Decidable (conflict k x y) := by
  unfold conflict fork reverseFork
  infer_instance

theorem collision {k : Key Char} (h : joint x y k) (broke : doublet k x y a b) : False := by
  obtain ⟨ne,e,p,q⟩ := broke
  have w := restrict (a:=a) (w:=[a,b]) h (by simp [e])
  exact ne (doubled w (.inr q) (by simpa [retain] using p)).symm

theorem impossible {k : Key Char} (g : conflict k x y) : ¬ joint x y k := by
  intro h
  rcases g with p|p|p|⟨a,b,q,v⟩|⟨a,b,q,v⟩
  · exact collision h p
  · exact collision h p
  · exact collision h p
  · have c := restrict (w:="GS8".toList) (a:='G') h
      (by simp [show "GS8".toList = ['G','S','8'] from rfl,a.symm,b.symm])
    rw [q,v] at c
    obtain ⟨f,m,n⟩ := common_walk c
    exact (by decide : 'S' ≠ '8') (m.1.symm.trans n.1)
  have c := restrict (w:="lOK".toList) (a:='l') h
    (by simp [show "lOK".toList = ['l','O','K'] from rfl,a.symm,b.symm])
  rw [q,v] at c
  obtain ⟨f,m,n⟩ := common_walk (Interior.reverseCommon c)
  exact (by decide : 'l' ≠ 'K') (m.1.symm.trans n.2.1)

theorem failures (d : Code) : ∀ p ∈ locations d, loose d p.1 p.2 = true →
    ∀ z ∈ removals (window d p.2), conflict (decode d) (sample d p.1) z := by
  cases d <;> decide +kernel

theorem reject : Reject := by
  intro d i j p z g k m n h
  by_cases l : loose d i j = true
  · have a : (i,j) ∈ locations d := found d ▸ (listPair d i j).mpr p
    have f := failures d _ a l z ((options _ _).mpr g)
    exact impossible f (same ⟨m,n⟩ h)
  exact robust.2.2.2 d i j p (by simpa using l) z (intact g) k ⟨m,n⟩ h

end Zodiac.Diagnosis
