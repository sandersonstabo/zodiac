import Zodiac.Covering.Bits
import Zodiac.Grid.Relation
import Zodiac.Partial.Criterion

namespace Zodiac.Covering

open Rotation Catalog Clues Partial Multiplicity

def inner := "AENz0KM[".toList

theorem domain : inner ⊆ z13 ∧ z13 ⊆ inner ∧ inner.Nodup ∧ inner.length = 8 ∧
    inner ⊆ glyphs ∧ z32 ⊆ glyphs ∧ units ⊆ alphabet := by decide +kernel

theorem shape : Shape := by
  rintro ⟨r,i⟩
  have len : z32.length = 32 := by decide +kernel
  simp [spots,apart,len]
  constructor
  · rintro ⟨a,ha,⟨b,hb,rfl,rfl⟩,h⟩
    omega
  rintro ⟨ar,rn,ai,ni,apart⟩
  exact ⟨r-1,by omega,⟨i-1,by omega,by omega,by omega⟩,apart⟩

def privatePins (m : Mask) := m.filter fun e => !inner.contains e.1

def Given (m : Mask) :=
  (signs (privatePins m)).Nodup ∧ m.length ≤ 13 ∧ values m ⊆ units

instance (m : Mask) : Decidable (Given m) := by unfold Given; infer_instance

def group (k : Key Char) (a : Char) := project k a inner

theorem group_iff {c a : Char} {k : Key Char} :
    c ∈ group k a ↔ c ∈ inner ∧ k c = a := Grid.projection

def Agrees (k : Key Char) (m : Mask) := ∀ i ∈ m, i.1 ∈ inner → k i.1 = i.2

def Supports (k : Key Char) (m : Mask) :=
  Agrees k m ∧ ∀ a ∈ units, Inside (group k a ++ fiber m a)

def Sound (k : Key Char) := Upper k inner ∧ ∀ a, Inside (group k a)

variable {k j : Key Char} {p : Spot} {m : Mask} {a : Char}

theorem hasCycle (good : Cycling j) {s : Word} (h : s ⊆ project j a glyphs) : Inside s := by
  obtain ⟨c,hc,sub⟩ := (classification.2.2.2 _ (fun _ hi => (Grid.projection.mp hi).1)).2.mp ((Grid.letters.mp good) a)
  exact ⟨c,hc,h.trans sub⟩

theorem shortSub (eq : z13.map j = z13.map k) (a : Char) : group k a ⊆ project j a glyphs := by
  intro i hi
  have h := group_iff.mp hi
  exact Grid.projection.mpr ⟨domain.2.2.2.2.1 h.1,(List.map_inj_left.mp eq i (domain.1 h.1)).trans h.2⟩

theorem original (eq : z13.map j = z13.map k) (good : Cycling j) (h : Upper j (z13 ++ z32)) :
    Sound k := by
  refine ⟨?_,fun a => hasCycle good (shortSub eq a)⟩
  intro i hi
  rw [← List.map_inj_left.mp eq i (domain.1 hi)]
  exact h i (List.mem_append_left _ (domain.1 hi))

theorem linked (eq : z13.map j = z13.map k) (good : Cycling j)
    (bound : signs m ⊆ glyphs) (ok : Matches j m) : Supports k m := by
  constructor
  · intro i hi inside
    rw [← List.map_inj_left.mp eq i.1 (domain.1 inside)]
    exact ok i hi
  intro a _
  apply hasCycle (a := a) good
  intro i hi
  rcases List.mem_append.mp hi with left|right
  · exact shortSub eq a left
  have mark := fiber_iff.mp right
  exact Grid.projection.mpr ⟨bound (sign_iff.mpr ⟨a,mark⟩),ok (i,a) mark⟩

def attach (k : Key Char) (m : Mask) :=
  (inner.map fun i => (i,k i)) ++ privatePins m

theorem attached (a i : Char) : (i,a) ∈ attach k m ↔
    (i ∈ inner ∧ k i = a) ∨ ((i,a) ∈ m ∧ i ∉ inner) := by
  simp [attach,privatePins]
  grind

theorem joined (k : Key Char) (m : Mask) : signs (attach k m) = inner ++ signs (privatePins m) := by
  simp [signs,attach,Function.comp_def]

theorem clean (k : Key Char) (h : Given m) :
    (signs (attach k m)).Nodup ∧ z13 ⊆ signs (attach k m) ∧ (attach k m).length ≤ 23 := by
  rw [joined]
  refine ⟨List.nodup_append.mpr ⟨domain.2.2.1,h.1,?_⟩,
    domain.2.1.trans (List.subset_append_left _ _),?_⟩
  · intro i hi j hj eq
    subst j
    obtain ⟨a,ha⟩ := sign_iff.mp hj
    simp [privatePins,hi] at ha
  · simp only [attach,List.length_append,List.length_map,domain.2.2.2.1]
    have length : (privatePins m).length ≤ m.length := List.length_filter_le _ _
    have := h.2.1
    omega

theorem realize (h : Given m) (sound : Sound k) (viable : Supports k m) :
    ∃ j : Key Char, z13.map j = z13.map k ∧ Matches j m ∧ Cycling j ∧ Upper j (z13 ++ z32) := by
  obtain ⟨nd,covered,len⟩ := clean k h
  have good : Compatible (attach k m) := by
    intro a
    apply Inside.allowed
    have inside (c : Char) (hc : c ∈ fiber (attach k m) a) :
        c ∈ group k a ∨ (c,a) ∈ m := by
      rw [fiber_iff,attached] at hc
      exact hc.imp group_iff.mpr And.left
    by_cases ha : a ∈ units
    · obtain ⟨v,hv,sub⟩ := viable.2 a ha
      exact ⟨v,hv,fun c hc => sub (List.mem_append.mpr ((inside c hc).imp id fiber_iff.mpr))⟩
    obtain ⟨v,hv,sub⟩ := sound.2 a
    refine ⟨v,hv,?_⟩
    intro c hc
    exact sub ((inside c hc).resolve_right fun u => ha (h.2.2 (value_iff.mpr ⟨c,u⟩)))
  obtain ⟨j,cyclesOk,matchAll,other⟩ := (criterion _ nd covered len).mpr good
  have eq (i : Char) (hi : i ∈ inner) : j i = k i :=
    matchAll (i,k i) ((attached _ _).mpr (.inl ⟨hi,rfl⟩))
  refine ⟨j,List.map_inj_left.mpr fun i hi => eq i (domain.2.1 hi),?_,cyclesOk,?_⟩
  · rintro ⟨i,a⟩ hi
    by_cases seen : i ∈ inner
    · exact (eq i seen).trans (viable.1 (i,a) hi seen)
    exact matchAll (i,a) ((attached _ _).mpr (.inr ⟨hi,seen⟩))
  intro i _
  by_cases w : i ∈ signs (attach k m)
  · obtain ⟨a,ha⟩ := sign_iff.mp w
    have same : j i = a := matchAll (i,a) ha
    rw [same]
    rcases (attached a i).mp ha with ⟨h1,h2⟩|⟨h1,_⟩
    · exact h2 ▸ sound.1 i h1
    exact domain.2.2.2.2.2.2 (h.2.2 (value_iff.mpr ⟨i,h1⟩))
  exact other i w

theorem extend (h : Given (pins p)) (sound : Sound k) (viable : Supports k (pins p)) :
    Works k p := realize h sound viable

end Zodiac.Covering
