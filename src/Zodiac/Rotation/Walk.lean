import Zodiac.Rotation.Statements

namespace Zodiac.Rotation

def Walk (next : Char → Char) : Word → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => next a = b ∧ Walk next (b :: rest)

variable {f g : Char → Char} {x y c : Word} {a b : Char}

theorem walk_tail (h : Walk f (a :: x)) : Walk f x := by
  cases x with
  | nil => trivial
  | cons _ _ => exact h.2

theorem walk_drop (front : Word) (h : Walk f (front ++ x)) : Walk f x := by
  induction front with
  | nil => exact h
  | cons _ _ ih => exact ih (walk_tail h)

theorem walk_take (h : Walk f (x ++ y)) : Walk f x := by
  induction x with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b rest => exact ⟨h.1, ih h.2⟩

theorem walk_segment (h : Walk f y) (part : List.IsInfix x y) : Walk f x := by
  obtain ⟨l, r, rfl⟩ := part
  exact walk_drop l (walk_take h)

theorem walk_join (h : Walk f (x ++ [a])) (t : Walk f (a :: y)) : Walk f (x ++ a :: y) := by
  induction x with
  | nil => exact t
  | cons b rest ih =>
    cases rest with
    | nil => exact ⟨h.1, t⟩
    | cons c cs => exact ⟨h.1, ih h.2⟩

theorem walk_change (h : Walk f (x ++ [a])) (e : ∀ b ∈ x, g b = f b) :
    Walk g (x ++ [a]) := by
  induction x with
  | nil => trivial
  | cons b rest ih =>
    have step := e b (by simp)
    have tail := ih (walk_tail h) (fun d hd => e d (by simp [hd]))
    cases rest with
    | nil => exact ⟨step.trans h.1, tail⟩
    | cons c cs => exact ⟨step.trans h.1, tail⟩

theorem make_next (last : Char) (unique : c.Nodup) : ∃ f, Walk f (c ++ [last]) := by
  induction c with
  | nil => exact ⟨id, trivial⟩
  | cons a xs ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp unique
    obtain ⟨f, valid⟩ := ih tail
    let next := fun b => if b = a then xs.headD last else f b
    have agree : ∀ b ∈ xs, next b = f b := by
      intro b hb
      have ne : b ≠ a := by
        rintro rfl
        exact absent hb
      simp [next, ne]
    have changed := walk_change valid agree
    refine ⟨next, ?_⟩
    cases xs with
    | nil => exact ⟨by simp [next], changed⟩
    | cons b bs => exact ⟨by simp [next], changed⟩

theorem repeated (h : c.Nodup) : ∃ f, ∀ n, Walk f (copies c n) := by
  cases c with
  | nil => exact ⟨id, fun n => by simp [copies, Walk]⟩
  | cons a xs =>
    obtain ⟨f, valid⟩ := make_next a h
    refine ⟨f, ?_⟩
    have all : ∀ n, Walk f (copies (a :: xs) n ++ [a]) := by
      intro n
      induction n with
      | zero => exact True.intro
      | succ n ih =>
        rw [copies, List.replicate_succ, List.flatten_cons, List.append_assoc]
        cases n with
        | zero => exact valid
        | succ n =>
          simp only [copies, List.replicate_succ, List.flatten_cons, List.append_assoc,
            List.cons_append] at ih ⊢
          exact walk_join (x := a :: xs) valid ih
    exact fun n => walk_take (all n)

theorem common_walk (h : Common x y) : ∃ f, Walk f x ∧ Walk f y := by
  obtain ⟨cycle, unique, ⟨u, left⟩, ⟨v, right⟩⟩ := h
  obtain ⟨next, all⟩ := repeated unique
  exact ⟨next, walk_segment (all u) left, walk_segment (all v) right⟩

theorem filter_fragment (p : Char → Bool) (h : Fragment c x) :
    Fragment (c.filter p) (x.filter p) := by
  obtain ⟨n, part⟩ := h
  refine ⟨n, ?_⟩
  simpa only [copies, List.filter_flatten, List.map_replicate] using part.filter p

theorem filter_common (p : Char → Bool) (h : Common x y) : Common (x.filter p) (y.filter p) := by
  obtain ⟨cycle, unique, u, v⟩ := h
  exact ⟨cycle.filter p, unique.sublist List.filter_sublist, filter_fragment p u, filter_fragment p v⟩

theorem reduce {α : Type} [DecidableEq α] {k : Key α} (h : Cycling k) (letter : α)
    (signs : Word) (same : ∀ s ∈ signs, k s = letter) :
    Common (retain signs z13) (retain signs z32) := by
  have erase (text : Word) : retain signs (project k letter text) = retain signs text := by
    unfold retain project
    rw [List.filter_filter]
    apply List.filter_congr
    intro c _
    by_cases mem : c ∈ signs
    · simp [mem, same c mem]
    · simp [mem]
  exact erase z13 ▸ erase z32 ▸ filter_common (fun s => signs.contains s) (h letter)

end Zodiac.Rotation
