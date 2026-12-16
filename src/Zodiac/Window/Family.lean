import Zodiac.Window.Fill

namespace Zodiac.Window

open Rotation Runs Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {x v : Word}

def seed (k : Key Char) : Key Char := fun s =>
  if s = 'L' then k 'N' else if s = 'P' then k '0' else if s = 'W' then k 'K' else k s

def completePath (g : Word) :=
  g.Nodup ∧ retain g z13.eraseDups <:+: copies g 3 ∧ retain g z32 <:+: copies g 3

instance (g : Word) : Decidable (completePath g) := by unfold completePath; infer_instance

def certified (extend : Bool) (p : SizeProfile) (k : Key Char) (a : Char) (g : Word) :=
  completePath g ∧ g.length = p a ∧ (∀ s ∈ anchor extend, s ∈ g ↔ seed k s = a)

def finiteCover (r : Word) (g : Char → Word) (k : Key Char) (p : SizeProfile) (extend : Bool) :=
  (∀ a ∈ r, certified extend p k a (g a)) ∧
    ∀ a ∈ r, ∀ b ∈ r, ∀ c, c ∉ anchor extend → c ∈ g a → c ∈ g b → a = b

def inBoth (k : Key Char) (extend : Bool) (o n : Char) (p q : SizeProfile) :=
  ∃ u, witness u extend (z13.map k) ∧ fits u p ∧ fits u q ∧ u 'O' = o ∧ u '9' = n

variable {r : Word} {g : Char → Word} {q : SizeProfile} {o n : Char}

theorem seedAgrees (k : Key Char) : signs.map (seed k) = signs.map k := by rfl

theorem placement (h : finiteCover r g k p extend) (al : r ⊆ Partial.alphabet) :
    ∃ l : Key Char, (∀ s ∈ anchor extend, l s = seed k s) ∧
      (∀ a ∈ r, ∀ c, l c = a ↔ c ∈ g a) := by
  have each (c : Char) : ∃ b : Char, (c ∈ anchor extend → b = seed k c) ∧
      (∀ a ∈ r, b = a ↔ c ∈ g a) := by
    by_cases old : c ∈ anchor extend
    · exact ⟨_,fun _ => rfl,fun a ha => ((h.1 a ha).2.2 c old).symm⟩
    by_cases used : ∃ a ∈ r, c ∈ g a
    · obtain ⟨b,hb,m⟩ := used
      refine ⟨b,fun v => (old v).elim,?_⟩
      intro a ha
      exact ⟨fun eq => eq ▸ m,h.2 b hb a ha c old m⟩
    refine ⟨' ',fun v => (old v).elim,?_⟩
    intro a ha
    have off : ' ' ∉ Partial.alphabet := by decide +kernel
    exact ⟨fun e => (off (e.symm ▸ al ha)).elim,fun u => (used ⟨a,ha,u⟩).elim⟩
  exact ⟨fun c => (each c).choose,fun c => (each c).choose_spec.1,
    fun a ha c => (each c).choose_spec.2 a ha⟩

theorem ready {l : Key Char} (h : finiteCover r g k p extend) (al : r ⊆ Partial.alphabet)
    (hmax : r.length ≤ 3) (closed : ∀ c ∈ "C9OA".toList, l c ∈ r)
    (same : ∀ a ∈ r, ∀ c, l c = a ↔ c ∈ g a) (size : ∀ a ∈ r, p a = q a) :
    pack l r q := by
  refine ⟨hmax,al,closed,?_⟩
  intro a ha
  have eq (w : Word) : project l a w = retain (g a) w := by
    apply List.filter_congr
    intro c _
    by_cases mem : c ∈ g a
    · simp [mem,(same a ha c).mpr mem]
    simp [mem,mt (same a ha c).mp mem]
  obtain ⟨⟨nd,x,y⟩,len,_⟩ := h.1 a ha
  unfold feasible
  rw [eq,eq]
  exact ⟨g a,nd,len.trans (size _ ha),⟨3,x⟩,3,y⟩

theorem deliver {q' : SizeProfile} (hp : between pad p) (hq : between pad q)
    (hq' : between pad q') (little : ∀ a, p a ≤ q a) (little' : ∀ a, p a ≤ q' a)
    (b : basic pad extend (signs.map k)) (h : finiteCover [k 'A',o,n] g k p extend)
    (al : [k 'A',o,n] ⊆ Partial.alphabet)
    (lengths : ∀ a ∈ [k 'A',o,n], p a = q a ∧ p a = q' a)
    (c : 'C' ∈ g (k 'A')) (u : 'O' ∈ g o) (v : '9' ∈ g n) :
    inBoth k extend o n q q' := by
  obtain ⟨l,old,same⟩ := placement h al
  have left : l 'C' = k 'A' := (same _ (by simp) _).mpr c
  have right : l 'O' = o := (same _ (by simp) _).mpr u
  have nine : l '9' = n := (same _ (by simp) _).mpr v
  have use (s : Char) (hs : s ∈ "AN0KLP".toList) : l s = seed k s :=
    old s ((show "AN0KLP".toList ⊆ anchor extend by cases extend <;> decide +kernel) hs)
  have a : l 'A' = k 'A' := use 'A' (by decide +kernel)
  have hstart : shares extend k l := by
    refine ⟨(List.map_congr_left fun s hs => old s ((trimmed extend).2.2 hs)).trans (seedAgrees k),
      left.trans a.symm,?_,?_,?_⟩
    · exact (use 'L' (by decide +kernel)).trans (use 'N' (by decide +kernel)).symm
    · exact (use 'P' (by decide +kernel)).trans (use '0' (by decide +kernel)).symm
    intro e
    exact (old 'W' (by rw [e]; decide +kernel)).trans (use 'K' (by decide +kernel)).symm
  have covered : ∀ c ∈ "C9OA".toList, l c ∈ [k 'A',o,n] := by simp [left,nine,right,a]
  have form {s : SizeProfile} (eq : ∀ a ∈ [k 'A',o,n], p a = s a) : pack l [k 'A',o,n] s :=
    ready h al (by simp) covered same eq
  obtain ⟨t,witness,tq,tq',retained⟩ := complete hp hq hq' little little' b hstart
    (form (fun _ _ => rfl)) (form (fun a ha => (lengths a ha).1))
    (form (fun a ha => (lengths a ha).2))
  exact ⟨t,witness,tq,tq',(retained 'O' (by decide +kernel)).trans right,
    (retained '9' (by decide +kernel)).trans nine⟩

end Zodiac.Window
