import Zodiac.Misprint.Minimum

namespace Zodiac.Misprint

abbrev Mark := Char × Char

def reliable (f : Copy) (k : Key Char) (q : Mark) :=
  k q.1 = q.2 ∧ q.1 ∈ (short ++ long).map f

def fixed := [('A','A'),('E','L'),('M','N'),('[','U'),('z','R'),('K','D')]

def exception (p : Placement) (i : Nat) : Prop :=
  (i = aSite p false ∨ i = nSite p false ∨ i = eSite p) ∧
  (i = aSite p true ∨ i = nSite p true ∨ i = eSite p)

instance (p : Placement) (i : Nat) : Decidable (exception p i) := by
  unfold exception
  infer_instance

def evidence (p : Placement) : List Mark :=
  fixed ++ ((glyphs p).filter (fun t => decide (¬exception p t.1))).map
    (fun t => (original t.1,t.2))

variable {f : Copy} {k : Key Char} {p : Placement}

theorem mark (h : Correct f k p) {i : Nat} {v : Char} (mem : (i,v) ∈ name ++ words p)
    (hi : i ∈ short ++ long) (given : i ∉ mistakes f) : reliable f k (original i,v) := by
  have kept : f i = original i := by
    apply Classical.byContradiction
    intro bad
    exact given (List.mem_filter.mpr ⟨hi,bne_iff_ne.mpr bad⟩)
  rw [← kept]
  exact ⟨h.1 _ mem,List.mem_map_of_mem hi⟩

theorem untouched (h : Correct f k p) (hp : layout p) (n : (mistakes f).length = 4)
    (i : Nat) (hi : i ∈ long) (ok : ¬exception p i) : i ∉ mistakes f := by
  intro bad
  apply ok
  have atSide (s : Bool) : i = aSite p s ∨ i = nSite p s ∨ i = eSite p := by
    obtain ⟨a,b,m,e,d,perm⟩ := saturated h hp n s
    have x := perm.mem_iff.mp bad
    simp at x
    have j := mem_long.mp hi
    have z : tip s = 5 ∨ tip s = 9 := by cases s <;> decide
    unfold separate at d
    grind
  exact ⟨atSide false,atSide true⟩

theorem protectedShort (h : Correct f k p) (hp : layout p) (n : (mistakes f).length = 4) :
    (1 ∉ mistakes f ∨ 12 ∉ mistakes f) ∧ (8 ∉ mistakes f ∨ 13 ∉ mistakes f) ∧
    2 ∉ mistakes f ∧ 4 ∉ mistakes f ∧ 6 ∉ mistakes f ∧ 10 ∉ mistakes f := by
  obtain ⟨a,b,m,e,d,perm⟩ := saturated h hp n false
  have dist : 14 ≤ aSite p false ∧ 14 ≤ nSite p false ∧ 14 ≤ eSite p := by
    have i := (a_ok p false).1
    have j := (n_ok hp false).1
    unfold eSite
    unfold layout at hp
    omega
  have z : tip false = 5 := rfl
  unfold separate at d
  simp [perm.mem_iff]
  omega

theorem stable (h : Correct f k p) (hp : layout p) (n : (mistakes f).length = 4) :
    ∀ q ∈ fixed, reliable f k q := by
  obtain ⟨a,m,l,r,d,u⟩ := protectedShort h hp n
  intro q hq
  simp [fixed] at hq
  have atPos (i : Nat) (v : Char) (hi : (i,v) ∈ name) (hs : i ∈ short) (ok : i ∉ mistakes f) :=
    mark h (List.mem_append_left _ hi) (List.mem_append_left _ hs) ok
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases a with g|g
    · exact atPos 1 'A' (by decide) (by decide) g
    · exact atPos 12 'A' (by decide) (by decide) g
  · exact atPos 2 'L' (by decide) (by decide) l
  · rcases m with g|g
    · exact atPos 8 'N' (by decide) (by decide) g
    · exact atPos 13 'N' (by decide) (by decide) g
  · exact atPos 10 'U' (by decide) (by decide) u
  · exact atPos 4 'R' (by decide) (by decide) r
  · exact atPos 6 'D' (by decide) (by decide) d

theorem inBounds (hp : layout p) (q : Site) (hq : q ∈ glyphs p) : q.1 ∈ long := by
  rw [mem_long]
  unfold layout at hp
  simp [glyphs] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega

theorem anchors (h : Correct f k p) (hp : layout p) (n : (mistakes f).length = 4) :
    ∀ q ∈ evidence p, reliable f k q := by
  intro q hq
  rcases List.mem_append.mp hq with t|t
  · exact stable h hp n _ t
  obtain ⟨⟨i,l⟩,hi,rfl⟩ := List.mem_map.mp t
  obtain ⟨hword,hsafe⟩ := List.mem_filter.mp hi
  have il := inBounds hp _ hword
  rw [← spell] at hword
  exact mark h (List.mem_append_right _ hword) (List.mem_append_right _ il)
    (untouched h hp n i il (of_decide_eq_true hsafe))

end Zodiac.Misprint
