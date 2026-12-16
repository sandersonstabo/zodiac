import Zodiac.Retention.Totals

namespace Zodiac.Retention

open Rotation Runs Window Overlap

set_option maxRecDepth 32768
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {α : Type} [DecidableEq α] {f : Key α} {k : Key Char} {p : SizeProfile}
variable {x y z t w : Word} {a b c : Char} {i j n : Nat} {pad extend : Bool}

def isolated (k : Key α) (a : Char) := ∀ b ∈ z32, k b = k a → b = a

def Flexible : Prop :=
  ∀ {α : Type} [DecidableEq α] (g : Key α), reduced g → links g → ∀ u, sampled u →
    (joint u z32 g ↔ limited u ∧ (1 < u.count 'M' → isolated g 'M'))

def FreeExact : Prop :=
  ∀ (g : Key Char), conjunctionShape none false g → links g → ∀ x, sampled x →
    joint x z32 g → x.Nodup ∧ x.length ≤ 8

def FreeAltered : Prop :=
  ∀ d ∈ Forward.options true,
    ∃ k, conjunctionShape (some d) true k ∧ alphabetic k ∧ simple k ∧
      run k 0 25 6 ∧ joint longest z32 k

theorem constant (h : ∀ b ∈ x, b = a) : Fragment [a] x :=
  ⟨x.length,[],[],by rw [copiesOne,List.nil_append,List.append_nil]; exact List.eq_replicate_iff.mpr ⟨rfl,h⟩⟩

theorem flexible : Flexible := by
  intro _ _ g r l u h
  have on : occurs z32 := by unfold occurs; decide
  have incl := sub h
  constructor
  · intro ok
    refine ⟨required h on l ok,fun many b m eq => ?_⟩
    have c : 'M' ∈ u := List.count_pos_iff.mp (by omega)
    have two : 1 < (project g (g 'M') u).count 'M' := by
      unfold project
      rwa [List.count_filter (by simp)]
    have e : b ∈ project g (g 'M') z32 := List.mem_filter.mpr ⟨m,decide_eq_true eq⟩
    exact doubled (ok (g 'M')) (.inl (twice two (oneSign r.1 incl (incl c)))) (.inr e)
  rintro ⟨low,many⟩ d
  by_cases ok : ∃ c ∈ u, g c = d ∧ 1 < u.count c
  · obtain ⟨c,m,rfl,gt⟩ := ok
    obtain rfl := remaining h low gt
    refine ⟨['M'],by simp,constant (oneSign r.1 incl (incl m)),constant ?_⟩
    intro b mb
    obtain ⟨v,eq⟩ := List.mem_filter.mp mb
    exact many gt b v (of_decide_eq_true eq)
  obtain ⟨v,nd,a,b⟩ := r.2 d
  refine ⟨v,nd,canRead r.1 incl ?_ ?_,b⟩
  · intro c m eq
    exact mem_fragment a (List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (incl m), decide_eq_true eq⟩)
  exact fun c m e g => (ok ⟨c,m,e,g⟩).elim

theorem freeExact : FreeExact := by
  intro g p hl u h j
  have a : g 'M' = 'N' := congrArg (fun t : Word => t.getD 1 ' ') p.2.2
  have b : g '?' = 'N' := congrArg (fun t : Word => t.getD 4 ' ') p.2.2
  have e : u.count 'M' ≤ 1 := unaccompanied j
    (fun m => (by decide : '?' ∉ z13) (sub h m)) (by decide : '?' ∈ z32) (a.trans b.symm)
  have l := required h (by unfold occurs; decide : occurs z32) hl j
  have len := (lengthBound h l).1
  refine ⟨once ?_, by omega⟩
  intro c
  apply Nat.le_of_not_gt
  intro gt
  obtain rfl := remaining h l gt
  omega

end Zodiac.Retention
