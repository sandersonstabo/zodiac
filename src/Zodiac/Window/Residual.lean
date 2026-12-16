import Zodiac.Window.Anchor

namespace Zodiac.Window

open Rotation Runs Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {x v : Word}

open Marginal.Coincidence (room total board locations extension)

def residual (p : SizeProfile) (r : Word) : SizeProfile :=
  fun a => if a ∈ r then 0 else p a

def away (k : Key Char) (r u : Word) := u.filter fun a => !(r.contains (k a))

def fillable (k : Key Char) (r u : Word) (p : SizeProfile) :=
  room (residual p r) u k ∧ ∀ c ∈ u, k c ∉ r

def pack (k : Key Char) (r : Word) (p : SizeProfile) :=
  r.length ≤ 3 ∧ r ⊆ Partial.alphabet ∧
  (∀ c ∈ "C9OA".toList, k c ∈ r) ∧ ∀ a ∈ r, feasible k a (p a)

theorem awayIff {c : Char} {r u : Word} : c ∈ away k r u ↔ c ∈ u ∧ k c ∉ r := by
  simp [away]

theorem residualBound (hp : between pad p) (r : Word) (hr : r.length ≤ 3) :
    28 ≤ total (residual p r) := by
  have lose (v : Word) (a : Char) :
      total (residual p v) ≤ total (residual p (a::v)) + 7 := by
    have cost (xs : Word) : (xs.map (residual p v)).sum ≤
        (xs.map (residual p (a::v))).sum + xs.count a * 7 := by
      induction xs with
      | nil => simp
      | cons b xs ih =>
        rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.count_cons]
        by_cases eq : b = a
        · subst b
          have high := hp.2 a
          simp only [beq_self_eq_true,ite_true,Nat.add_mul,Nat.one_mul]
          unfold residual at *
          split <;> omega
        have e : residual p (a::v) b = residual p v b := by simp [residual,eq]
        simp [e,eq]
        omega
    have all := cost Partial.alphabet
    have low := List.nodup_iff_count.mp (by decide +kernel : Partial.alphabet.Nodup) a
    unfold total
    omega
  have every (v : Word) : total p ≤ total (residual p v) + v.length * 7 := by
    induction v with
    | nil => simp [show residual p [] = p from by funext a; simp [residual]]
    | cons a v ih =>
      have s := lose v a
      rw [List.length_cons]
      omega
  have pos := supplies hp
  have b := every r
  omega

theorem shorter {u : Word} (h : room p u k) (r : Word) :
    room (residual p r) (away k r u) k := by
  have sub : (away k r u).Sublist u := List.filter_sublist
  refine ⟨(sub.map k).subset.trans h.1,?_⟩
  intro a
  by_cases m : a ∈ r
  · have zero : a ∉ (away k r u).map k := by
      intro ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact (awayIff.mp hb).2 m
    simp [List.count_eq_zero_of_not_mem zero]
  rw [residual,ite_eq_right m]
  exact Nat.le_trans ((sub.map k).count_le a) (h.2 a)

theorem trimmed (extend : Bool) :
    (anchor extend).Nodup ∧ anchor extend ⊆ board ∧ signs ⊆ anchor extend := by
  cases extend <;> decide +kernel

def space (extend : Bool) (k : Key Char) (r : Word) :=
  away k r (anchor extend) ++ away k r (board.filter (fun s => !(anchor extend).contains s))

theorem outer (c : Char) : c ∈ board ↔ c ∈ z13 ++ z32 :=
  ⟨locations.2.2.1 _ ,locations.2.2.2.1 _⟩

theorem area {r : Word} {c : Char} :
    c ∈ space extend k r ↔ c ∈ board ∧ k c ∉ r := by
  have incl := (trimmed extend).2.1
  rw [space,List.mem_append,awayIff,awayIff,List.mem_filter]
  by_cases mem : c ∈ anchor extend
  · simp [mem,incl mem]
  simp [mem]

theorem spaceLength {r : Word} (cover : ∀ c ∈ "C9OA".toList, k c ∈ r) :
    (space extend k r).Nodup ∧ (space extend k r).length ≤ 28 := by
  have nd : (space extend k r).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨(trimmed extend).1.sublist List.filter_sublist,
      (locations.1.sublist List.filter_sublist).sublist List.filter_sublist,?_⟩
    rintro a ha _ hb rfl
    have m := (awayIff.mp ha).1
    have t := (List.mem_filter.mp (awayIff.mp hb).1).2
    simp [m] at t
  let spare := board.filter fun c => !"C9OA".toList.contains c
  have bound : spare.length = 28 := by decide +kernel
  refine ⟨nd, bound ▸ nd.length_le_of_subset (l₂ := spare) ?_⟩
  intro c hc
  obtain ⟨mem,h⟩ := area.mp hc
  have off : c ∉ "C9OA".toList := fun v => h (cover c v)
  apply List.mem_filter.mpr
  exact ⟨mem,by simpa using off⟩

theorem reserve {r : Word} (hp : between pad p) (h : room p (anchor extend) k) (lock : pack k r p) :
    ∃ f, (∀ c ∈ away k r (anchor extend), f c = k c) ∧ fillable f r (space extend k r) p := by
  obtain ⟨nd,len⟩ := spaceLength (extend := extend) lock.2.2.1
  obtain ⟨f,old,valid⟩ := extension (residual p r) _ _ nd
    (Nat.le_trans len (residualBound hp r lock.1)) k (shorter h r)
  refine ⟨f,old,valid,?_⟩
  intro c hc m
  have high := valid.2 (f c)
  have low := List.count_pos_iff.mpr (List.mem_map.mpr ⟨c,hc,rfl⟩ :
    f c ∈ (space extend k r).map f)
  change ((space extend k r).map f).count (f c) ≤ residual p r (f c) at high
  rw [residual,ite_eq_left m] at high
  omega

end Zodiac.Window
