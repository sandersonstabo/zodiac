import Zodiac.Runs.Spare
import Zodiac.Runs.Exceptions

namespace Zodiac.Runs

open Rotation

variable {t : Trio} {e z : Char} {p : SizeProfile} {m : Layout} {part : Word}

def prepared (m : Layout) (pair : Word) :=
  m ∈ [Layout.narrow,.wide] ∧ fitting early ((fringe m).take 2) pair ∧ fitting late ((fringe m).take 2) pair

instance (m : Layout) (pair : Word) : Decidable (prepared m pair) := by unfold prepared; infer_instance

theorem heads :
    (∀ d ∈ singles, prepared .narrow ['O',d] ∧ prepared .narrow ['S',d]) ∧
    prepared .wide ['O','S'] ∧ singles ⊆ reserved ∧ 'O' ∉ singles ∧ 'S' ∉ singles := by
  decide +kernel

def selectedHead (t : Trio) (e z : Char) (m : Layout) (pair : Word) :=
  prepared m pair ∧ pair ⊆ stock t ∧ e ∉ pair ∧ z ∉ pair

theorem pick (b : base t) (h : ¬ reservedPair e z) :
    ∃ m pair, selectedHead t e z m pair := by
  obtain ⟨ready,wide,sub,no,ns⟩ := heads
  have one : ∃ d ∈ singles, d ∉ triple t := by
    by_cases yes : singles ⊆ triple t
    · have impossible : 4 ≤ 3 := (by decide +kernel : singles.Nodup).length_le_of_subset yes
      omega
    unfold List.Subset at yes
    grind
  obtain ⟨d,hd,unused⟩ := one
  have m := sub hd
  have o : 'O' ∈ reserved := by decide +kernel
  have s : 'S' ∈ reserved := by decide +kernel
  have slotD := saved.mpr ⟨m,unused⟩
  have slotO : 'O' ∈ stock t := saved.mpr ⟨o,fun g => no (b.2 g)⟩
  have slotS : 'S' ∈ stock t := saved.mpr ⟨s,fun g => ns (b.2 g)⟩
  have od : 'O' ≠ d := by intro eq; exact no (eq ▸ hd)
  have sd : 'S' ≠ d := by intro eq; exact ns (eq ▸ hd)
  have os : 'O' ≠ 'S' := by decide
  unfold reservedPair at h
  by_cases dFree : e ≠ d ∧ z ≠ d
  · by_cases oFree : e ≠ 'O' ∧ z ≠ 'O'
    · exact ⟨_,_,(ready _ hd).1,by simp [slotO,slotD],by simp [oFree.1,dFree.1],by simp [oFree.2,dFree.2]⟩
    exact ⟨_,_,(ready _ hd).2,by simp [slotS,slotD],by simp; grind,by simp; grind⟩
  exact ⟨_,_,wide,by simp [slotO,slotS],by simp; grind,by simp; grind⟩

theorem reserveJoin (which : older p) (pick : selectedHead t e z m part) :
    fitting p (fringe m) (part ++ spareInk e z) := by
  obtain ⟨⟨mode,a,b⟩,sub,_,_⟩ := pick
  have fit : fitting p ((fringe m).take 2) part := by
    rcases which with rfl|rfl
    · exact a
    exact b
  obtain ⟨more,outside,-⟩ := extra mode which e z
  have free : ∀ x ∈ reserved, ∀ y ∈ longPool ++ shortPool, x ≠ y := by decide +kernel
  have eq : (fringe m).take 2 ++ (highRows m ++ lowRows m) = fringe m := by cases m <;> decide +kernel
  have joined := assemble fit more (fun c hc d hd => free c (saved.mp (sub hc)).1 d (outside hd))
  rw [eq] at joined
  exact joined

theorem distinctLabels (b : base t) (pick : selectedHead t e z m part) :
    ∀ c ∈ initial t e z, ∀ d ∈ part ++ spareInk e z, c ≠ d := by
  obtain ⟨⟨mode,_⟩,sub,no,nz⟩ := pick
  obtain ⟨-,far,a,d⟩ := extra mode (.inl rfl) e z
  have rule : ∀ x ∈ singles ++ ['L','J'], x ∉ longPool ++ shortPool := by decide +kernel
  have skip : ∀ x ∈ ['L','J'], x ∉ reserved := by decide +kernel
  intro c hc _ hd eq
  subst c
  rcases List.mem_append.mp hc with old|last
  · rcases List.mem_append.mp hd with r|s
    · exact (saved.mp (sub r)).2 old
    exact rule _ (List.mem_append_left _ (b.2 old)) (far s)
  have ne : e ∉ part ++ spareInk e z := by simp [no,a]
  have nu : z ∉ part ++ spareInk e z := by simp [nz,d]
  have banned (c : Char) (h : c ∈ ['L','J']) : c ∉ part ++ spareInk e z := by
    intro hm
    rcases List.mem_append.mp hm with r|s
    · exact skip _ h (saved.mp (sub r)).1
    exact rule _ (List.mem_append_right _ h) (far s)
  have f := banned 'L' (by simp)
  have g := banned 'J' (by simp)
  split at last <;> simp at last <;> grind

theorem commonBuild (b : base t) (op : optionPair t e z) (h : ¬reservedPair e z) :
    constantKey (spell t e z) := by
  obtain ⟨m,pair,choice⟩ := pick b h
  have ink := distinctLabels b choice
  have u := buildKey (.inl rfl) b op (reserveJoin (.inl rfl) choice) ink
  have v := buildKey (.inr rfl) b op (reserveJoin (.inr rfl) choice) ink
  exact ⟨_,u.1,u.2,v.2⟩

theorem fixedIff (x : Word) : constantKey x ↔ retained x := by
  refine ⟨necessaryFixed,?_⟩
  rintro ⟨_,_,_,b,op,h,rfl⟩
  exact commonBuild b op h

theorem fixedAllows (x : Word) : constantKey x → flexible x := by
  rintro ⟨_,m,a,b⟩
  exact ⟨⟨_,m,a⟩,⟨_,m,b⟩⟩

theorem separateIff (x : Word) : flexible x ↔ possible x := by
  refine ⟨necessarySeparate,?_⟩
  rintro ⟨t,e,z,b,op,rfl⟩
  by_cases h : reservedPair e z
  · exact special b op h
  exact fixedAllows _ (commonBuild b op h)

theorem robustCounts : RobustCounts := by
  have separate := possibleSize.transport (fun x => (separateIff x).symm)
  have same := retainedSize.transport (fun x => (fixedIff x).symm)
  exact ⟨separateIff,fixedIff,separate,same,separate.diff same fixedAllows⟩

end Zodiac.Runs
