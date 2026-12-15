import Zodiac.Lapses.Floor

namespace Zodiac.Lapses

def literalOrder : Schedule := fun l => if l == 'E' then "EZpW+6N".toList else witness l

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem literalLegal : legal literalOrder := by
  intro l h
  by_cases eq : l = 'E'
  · subst l
    unfold valid
    decide +kernel
  · simpa [valid,literalOrder,eq] using witnessLegal l h

theorem points :
    (moves 0 = 0 ∧ complete 0 literalOrder = 50) ∧
    (moves 2 = 1 ∧ complete 2 witness = 36) ∧
    (moves 34 = 2 ∧ complete 34 witness = 29) ∧
    (moves 43 = 4 ∧ complete 43 witness = 16) := by decide +kernel

def envelope (p d : Nat) :=
  min (4*p+16*d) (min (2*p+29*d) (min (p+36*d) (50*d)))

theorem frontier {p d n v : Nat} (hp : 0 < p) (hd : 0 < d)
    (hv : required n ≤ v) :
    envelope p d ≤ p*n + d*v ∧
    (p*n + d*v ≤ envelope p d →
    (n = 4 ∧ v = 16 ∧ 2*p ≤ 13*d) ∨
    (n = 2 ∧ v = 29 ∧ 13*d ≤ 2*p ∧ p ≤ 7*d) ∨
    (n = 1 ∧ v = 36 ∧ 7*d ≤ p ∧ p ≤ 14*d) ∨
    (n = 0 ∧ v = 50 ∧ 14*d ≤ p)) := by
  have rows : envelope p d ≤ 4*p+16*d ∧ envelope p d ≤ 2*p+29*d ∧
      envelope p d ≤ p+36*d ∧ envelope p d ≤ 50*d := by
    simpa only [envelope,Nat.le_min] using Nat.le_refl (envelope p d)
  obtain ⟨r4,r2,r1,r0⟩ := rows
  have low : envelope p d ≤ p*n + d*required n := by
    rcases Nat.lt_or_ge n 4 with h|h
    · have g : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases g with rfl|rfl|rfl|rfl <;> simp only [required] <;> omega
    · have e : required n = 16 := by unfold required; split <;> omega
      have z := Nat.mul_le_mul_left p h
      rw [e]
      omega
  refine ⟨Nat.le_trans low (Nat.add_le_add_left (Nat.mul_le_mul_left d hv) _),?_⟩
  intro best
  have e : v = required n :=
    Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left (Nat.le_trans best low)) hd) hv
  subst v
  clear hv low
  rcases Nat.lt_or_ge n 4 with h|h
  · have g : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases g with rfl|rfl|rfl|rfl
    · exact .inr (.inr (.inr ⟨rfl,rfl,by simp only [required] at best; omega⟩))
    · exact .inr (.inr (.inl ⟨rfl,rfl,by simp only [required] at best; omega⟩))
    · exact .inr (.inl ⟨rfl,rfl,by simp only [required] at best; omega⟩)
    · simp only [required] at best
      omega
  · have a : required n = 16 := by unfold required; split <;> omega
    rw [a] at best
    have ne : n = 4 := by
      apply Classical.byContradiction
      intro b
      have c := Nat.mul_lt_mul_of_pos_left (show 4 < n by omega) hp
      omega
    subst n
    exact .inl ⟨rfl,rfl,by omega⟩

theorem tradeoff : Tradeoff := by
  intro p d hp hd m
  obtain ⟨⟨n0,v0⟩,⟨n1,v1⟩,⟨n2,v2⟩,⟨n4,v4⟩⟩ := points
  constructor
  · rintro ⟨c,h,best⟩
    have low : charge p d m c ≤ envelope p d := by
      have a := best 0 literalOrder literalLegal
      have b := best 2 witness witnessLegal
      have g := best 34 witness witnessLegal
      have j := best 43 witness witnessLegal
      unfold charge at *
      rw [n0,v0] at a
      rw [n1,v1] at b
      rw [n2,v2] at g
      rw [n4,v4] at j
      rw [envelope,Nat.le_min,Nat.le_min,Nat.le_min]
      omega
    obtain ⟨base,z,o,t,f⟩ := guarantee m c h
    rcases (frontier hp hd base).2 low with ⟨n,v,q⟩|⟨n,v,q⟩|⟨n,v,q⟩|⟨n,_,q⟩
    · exact .inl ⟨f n v,q⟩
    · exact .inr (.inl ⟨t n v,q⟩)
    · exact .inr (.inr (.inl ⟨o n v,q⟩))
    · exact .inr (.inr (.inr ⟨z n,q⟩))
  · suffices (Range p d m → ∃ c, legal c ∧ charge p d m c ≤ envelope p d) by
      intro r
      obtain ⟨c,h,v⟩ := this r
      exact ⟨c,h,fun n s t => Nat.le_trans v (frontier hp hd (guarantee n s t).1).1⟩
    rintro (⟨rfl,u⟩|⟨rfl,u,w⟩|⟨rfl,u,w⟩|⟨rfl,u⟩)
    · exact ⟨witness,witnessLegal,by rw [charge,n4,v4,envelope,Nat.le_min,Nat.le_min,Nat.le_min]; omega⟩
    · exact ⟨witness,witnessLegal,by rw [charge,n2,v2,envelope,Nat.le_min,Nat.le_min,Nat.le_min]; omega⟩
    · exact ⟨witness,witnessLegal,by rw [charge,n1,v1,envelope,Nat.le_min,Nat.le_min,Nat.le_min]; omega⟩
    · exact ⟨literalOrder,literalLegal,by rw [charge,n0,v0,envelope,Nat.le_min,Nat.le_min,Nat.le_min]; omega⟩

theorem unitPenalty : UnitPenalty := by
  refine ⟨?_,⟨witness,witnessLegal,?_⟩,?_⟩
  · intro m
    rw [tradeoff 1 1 (by decide) (by decide) m]
    simp [Range]
  · rw [charge,points.2.2.2.1,points.2.2.2.2]
  · decide +kernel

end Zodiac.Lapses
