import Zodiac.Alignment.Statements

namespace Zodiac.Alignment

variable {α β : Type}

theorem uniqueUnion {xs : List α} {f : α → List β}
    (distinct : xs.Nodup) (each : ∀ a, (f a).Nodup)
    (separate : ∀ a b p, p ∈ f a → p ∈ f b → a = b) :
    (xs.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  exact ⟨fun a _ => each a, List.Pairwise.imp (fun neq x hx y hy (eq : x = y) =>
    neq (separate _ _ x hx (eq.symm ▸ hy))) distinct⟩

theorem uniqueImage {xs : List α} {f : α → β}
    (distinct : xs.Nodup) (inj : ∀ a b, f a = f b → a = b) :
    (xs.map f).Nodup := by
  exact List.pairwise_map.mpr (List.Pairwise.imp (fun ne eq => ne (inj _ _ eq)) distinct)

def grid (xs : List α) (ys : List β) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

theorem in_grid {xs : List α} {ys : List β} {p : α × β} :
    p ∈ grid xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  obtain ⟨u,v⟩ := p
  simp [grid]

theorem uniqueGrid {xs : List α} {ys : List β} (h : xs.Nodup) (g : ys.Nodup) :
    (grid xs ys).Nodup := by
  apply uniqueUnion h
  · exact fun _ => uniqueImage g (fun _ _ eq => (Prod.mk.inj eq).2)
  · intro x y p a b
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨_,_,eq⟩ := List.mem_map.mp b
    exact (Prod.mk.inj eq).1.symm

def kinds : Quality → List Pattern
  | .perfect => [(true,true,true,true,true)]
  | _ => [(true,true,true,true,true), (false,true,true,true,true),
      (true,false,true,true,true), (true,true,false,true,true),
      (true,true,true,false,true), (true,true,true,true,false)]

theorem kind_iff (q : Quality) (b : Pattern) :
    b ∈ kinds q ↔ threshold q ≤ (elements b).count true := by
  obtain ⟨a,e,m,k,z⟩ := b
  cases q <;> cases a <;> cases e <;> cases m <;> cases k <;> cases z <;> decide

def pool (q : Quality) (c : Char) (b : Bool) :=
  (List.finRange 26).filter fun s =>
    exactAt 0 c s == b && (q != .close || nearAt 0 c s)

def block (q : Quality) (b : Pattern) : List Placement :=
  let ps := grid (pool q 'A' b.1)
    (grid (pool q 'E' b.2.1)
      (grid (pool q 'M' b.2.2.1)
        (grid (pool q '[' b.2.2.2.1) (pool q 'z' b.2.2.2.2))))
  ps.filter fun p => decide (elements p).Nodup

def zero (q : Quality) := (kinds q).flatMap (block q)

theorem in_pool {q : Quality} {c : Char} {b : Bool} {s : Slot} :
    s ∈ pool q c b ↔ exactAt 0 c s = b ∧ (q = .close → nearAt 0 c s = true) := by
  cases q <;> simp [pool, List.mem_finRange]

theorem in_block {q : Quality} {p : Placement} {b : Pattern} :
    p ∈ block q b ↔ (elements p).Nodup ∧ matchesAt 0 p = b ∧
      (q = .close → (elements (tests (nearAt 0) p)).all id = true) := by
  obtain ⟨a,e,m,k,z⟩ := b
  simp only [block, List.mem_filter, decide_eq_true_eq, in_grid, in_pool, matchesAt,
             tests, Prod.mk.injEq]
  have all (v : Pattern) : (elements v).all id = true ↔
      v.1 = true ∧ v.2.1 = true ∧ v.2.2.1 = true ∧ v.2.2.2.1 = true ∧ v.2.2.2.2 = true := by
    simp [elements]
  rw [all]
  grind

theorem pool_unique (q : Quality) (c : Char) (b : Bool) : (pool q c b).Nodup :=
  (List.nodup_finRange 26).sublist List.filter_sublist

theorem block_unique (q : Quality) (b : Pattern) : (block q b).Nodup :=
  (uniqueGrid (pool_unique _ _ _)
    (uniqueGrid (pool_unique _ _ _)
      (uniqueGrid (pool_unique _ _ _)
        (uniqueGrid (pool_unique _ _ _) (pool_unique _ _ _))))).sublist List.filter_sublist

theorem zero_unique (q : Quality) : (zero q).Nodup := by
  apply uniqueUnion (show (kinds q).Nodup by cases q <;> decide) (block_unique q)
  intro a b p x y
  exact (in_block.mp x).2.1.symm.trans (in_block.mp y).2.1

theorem in_zero {q : Quality} {p : Placement} :
    p ∈ zero q ↔ Accept q 0 p := by
  simp only [zero, List.mem_flatMap, in_block, kind_iff, Accept]
  exact ⟨fun ⟨_,h,a,eq,c⟩ => ⟨a,eq.symm ▸ h,c⟩,
         fun ⟨a,h,c⟩ => ⟨_,h,a,rfl,c⟩⟩

end Zodiac.Alignment
