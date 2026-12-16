import Zodiac.Correction.Link

namespace Zodiac.Correction

open Rotation Overlap Transfer
open Inverse (atPos)
open Forward (Near fill change clean edits)
open Local (menu joins text headText)
open Grammar (Expr)

set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

variable {w u v t x y z : Word} {a b c : Char} {k : Key Char} {i j n : Nat} {d : Bool}
variable {q r : Expr} {s : String} {p : Slot} {g : Record}
variable {act : Action} {b₀ : Char}

theorem existingTape (k : Key Char) : Survivor.tape.set 5 (select k) ⊆ z13 ++ z32 := by
  unfold select
  split <;> decide +kernel

theorem unchanged (e : k b ≠ a) (n : i < u.length) (d : k (atPos u i) ≠ a) :
    project k a (u.set i b) = project k a u := by
  induction u generalizing i with
  | nil => simp at n
  | cons c u ih =>
    cases i with
    | zero =>
      change k c ≠ a at d
      simp [project,d,e]
    | succ i =>
      have g := ih (i:=i) (by simpa using n) d
      simp only [project,List.set_cons_succ,List.filter_cons] at *
      rw [g]

theorem restricted : ∀ s ∈ Survivor.readings, ∀ a ∈ ['T','C'], ∀ b ∈ ['K','V'], ∀ f ∈ [true,false],
    (a = 'T' → (b = 'K' ↔ f = true)) →
      Survivor.passes s (Survivor.tape.set 5 b) (Survivor.trial a false false f) a := by
  decide +kernel

theorem jointBefore (m : x ∈ Survivor.readings) (h : Survivor.valid k) : joint x Survivor.tape k := by
  obtain ⟨_,_,_,g,p,_⟩ := (Survivor.robust _).mp h
  simp only [Survivor.readings,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact g
  exact p

theorem jointAfter (m : x ∈ Survivor.readings) (h : Survivor.valid k) :
    joint x (Survivor.tape.set 5 (select k)) k := by
  intro a
  by_cases d : a ∈ ['T','C']
  · have included : x ⊆ z13 ++ z32 :=
      (by decide +kernel : ∀ x ∈ Survivor.readings, x ⊆ z13 ++ z32) _ m
    have y : a ∈ Partial.alphabet ∧ a ∉ Survivor.adjacent ∧ a ∉ Survivor.unused :=
      (by decide +kernel : ∀ a ∈ ['T','C'],
        a ∈ Partial.alphabet ∧ a ∉ Survivor.adjacent ∧ a ∉ Survivor.unused) _ d
    obtain ⟨r,e⟩ := Survivor.necessary h
    have q : (k 'N' == a) = false := beq_eq_false_iff_ne.mpr fun g => y.2.1 (g ▸ r.1)
    have t : (k '0' == a) = false := beq_eq_false_iff_ne.mpr fun g => y.2.2 (g ▸ r.2.1)
    have f : select k ∈ ['K','V'] := by unfold select;split <;> simp
    have g : (k 'K' == a) ∈ [true,false] := by cases k 'K' == a <;> simp
    have l : a = 'T' → (select k = 'K' ↔ (k 'K' == a) = true) := by
      rintro rfl
      unfold select;split <;> simp_all only [beq_iff_eq] <;> decide
    rw [Survivor.copy e y.1 included,Survivor.copy e y.1 (existingTape k)]
    simp only [Survivor.read,q,t]
    obtain ⟨nd,p,u⟩ := restricted _ m _ d _ f _ g l
    exact ⟨_,nd,⟨4,p⟩,⟨4,u⟩⟩
  have E : k (select k) ≠ a := by rw [expected h]; exact fun r => d (by simp [← r])
  have C : k (atPos Survivor.tape 5) ≠ a := by
    change k 'O' ≠ a
    rw [valueO h];exact fun r => d (by simp [← r])
  rw [unchanged E (by decide +kernel : 5 < Survivor.tape.length) C]
  exact jointBefore m h a

theorem link : Link := by
  intro i j l n x m v k
  constructor
  · rintro ⟨r,u,t,p⟩
    have d := necessary _ _ l n _ m _ _ r
    have a : survives i j (v.map k) x k :=
      ⟨r.2.1,Copied.readNear (Outside.invert r.1) k,u⟩
    obtain ⟨b,w,e,g⟩ := (Transfer.classification i j l n _ x m k).mp a
    have y := (included l n).2.mpr b
    rw [y] at r d
    rw [w] at d
    have z : Survivor.valid k := ⟨t,e,x,m,g⟩
    exact ⟨b,z,corrected m z r p d w⟩
  rintro ⟨d,h,rfl⟩
  rw [(included l n).2.mpr d]
  exact ⟨⟨replaced (by decide +kernel), (placement h).symm ▸ Survivor.attained.2.2.1,
      jointAfter m h⟩,jointBefore m h,h.1,existingTape k⟩

theorem blocks : Blocks := by
  intro d
  cases d <;> decide +kernel

end Zodiac.Correction
