import Zodiac.Free.Boxes

namespace Zodiac.Free

open Rotation Clues Partial Covering Turns Counting

theorem slotsUnique (r : Nat) (i : Char) : (cells r i).Nodup :=
  List.Nodup.sublist List.filter_sublist (by decide +kernel : alphabet.Nodup)

theorem sameWords {k g : Key Char} {r : Nat} (u : conforms k r) (v : conforms g r) :
    pack.map k = pack.map g ↔ z32.map k = z32.map g := by
  rw [List.map_inj_left,List.map_inj_left]
  constructor
  · exact fun sub i hi => sub i ((order false).2.2 (List.mem_append_right _ hi))
  intro eq i hi
  have out : ∀ c ∈ pack, c ∈ z32 ∨ c ∈ ['K','N','0'] := by decide +kernel
  rcases out i hi with in32 | other
  · exact eq i in32
  obtain ⟨_,_,n,_,o,t,_⟩ := Only.keys (fixed u).1
  obtain ⟨_,_,m,_,d,w,_⟩ := Only.keys (fixed v).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at other
  rcases other with rfl|rfl|rfl <;> simp [n,m,o,d,t,w]

theorem oneBatch {r : Nat} (hr : r ∈ starts) (c : Char) (hc : c ∈ cells r 'C') :
    Size (batch r c) (amount r c) := by
  have nd (i : Char) (_ : i ∈ pack) : (row r c i).Nodup := by
    unfold row
    split
    · simp
    split
    · exact List.Nodup.sublist List.filter_sublist (slotsUnique r i)
    exact slotsUnique r i
  exact exchange (grid (by decide +kernel : pack.Nodup) nd)
    (fun _ u _ v => sameWords (leave hr hc u) (leave hr hc v))

theorem individual : Individual := by
  intro r hr
  have apart (a : Char) (_ : a ∈ cells r 'C') (b : Char) (_ : b ∈ cells r 'C')
      (t : Word) (u : batch r a t) (v : batch r b t) : a = b := by
    obtain ⟨k,g,eq⟩ := u
    obtain ⟨l,h,same⟩ := v
    exact (first g).symm.trans ((List.map_inj_left.mp (eq.trans same.symm) 'C' (by decide +kernel)).trans (first h))
  have parts := Size.sum (slotsUnique r 'C') (batch r) (amount r) (oneBatch hr) apart
  rw [degrees r hr] at parts
  apply parts.transport
  intro t
  constructor
  · rintro ⟨c,hc,k,g,e⟩
    exact ⟨k,(rule _ _).mpr (leave hr hc g),e⟩
  rintro ⟨k,h,e⟩
  have ok := (rule _ _).mp h
  exact ⟨_,member ok 'C' (by decide +kernel),k,enterRow ok,e⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem disjoint : ∀ r ∈ starts, ∀ s ∈ starts, r ≠ s →
    ((pins (r,9)).all fun p => (pins (s,9)).all fun q =>
      decide (p.1 ∈ z32 → p.1 = q.1 → p.2 = q.2)) = false := by decide +kernel

theorem total : Total := by
  have apart (r : Nat) (hr : r ∈ starts) (s : Nat) (hs : s ∈ starts)
      (t : Word) (u : full r t) (v : full s t) : r = s := by
    obtain ⟨k,g,eq⟩ := u
    obtain ⟨l,h,same⟩ := v
    by_cases matchStart : r = s
    · exact matchStart
    exfalso
    have den := disjoint r hr s hs matchStart
    rw [Bool.eq_false_iff] at den
    apply den
    simp only [List.all_eq_true,decide_eq_true_eq]
    intro p hp q hq here equal
    have ks := (fixed ((rule _ _).mp g)).2 p hp
    have ls := (fixed ((rule _ _).mp h)).2 q hq
    have eqn := List.map_inj_left.mp (eq.trans same.symm) p.1 here
    exact ks.symm.trans (eqn.trans ((congrArg l equal).trans ls))
  let size := fun r : Nat => if r = 20 then 147116550227732820 else 120456801622080000
  have totals := Size.sum (by decide +kernel : starts.Nodup) full size individual apart
  rw [show (starts.map size).sum = 749400558338132820 by decide +kernel] at totals
  apply totals.transport
  intro t
  constructor
  · rintro ⟨r,_,k,⟨deck,h⟩,eq⟩
    exact ⟨_,_,h,eq⟩
  rintro ⟨p,w,h,eq⟩
  obtain ⟨hr,spot⟩ := Only.choices h
  exact ⟨p.1,hr,w.key,⟨w.deck,spot ▸ h⟩,eq⟩

end Zodiac.Free
