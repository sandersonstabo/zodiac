import Zodiac.Counting.Resolve

namespace Zodiac.Counting

open Rotation Misprint

def expand : List Word → List Word
  | [] => [[]]
  | w :: rest => w.flatMap fun c => (expand rest).map (c :: ·)

theorem expands {s : Word} {A : Char → Word} (nd : s.Nodup) (w : Word) :
    w ∈ expand (s.map A) ↔ Draw s (Grid s A) w := by
  induction s generalizing w with
  | nil =>
    constructor
    · intro hw
      simp [expand] at hw
      subst w
      exact ⟨id,by simp [Grid],rfl⟩
    · rintro ⟨_,_,rfl⟩
      simp [expand]
  | cons a s ih =>
    obtain ⟨no,ns⟩ := List.nodup_cons.mp nd
    rw [splitGrid no,List.map_cons,expand,List.mem_flatMap]
    simp only [List.mem_map,ih ns]

theorem expandNd {ds : List Word} (h : ∀ d ∈ ds, d.Nodup) : (expand ds).Nodup := by
  induction ds with
  | nil => simp [expand]
  | cons d ds ih =>
    rw [expand,List.Nodup,List.pairwise_flatMap]
    have tail := ih (fun x hx => h _ (by simp [hx]))
    constructor
    · intro a _
      exact ndMap tail (fun _ _ _ _ eq => (List.cons.inj eq).2)
    · apply List.Pairwise.imp _ (h d (by simp))
      intro a b ne x hx y hy eq
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact ne (List.cons.inj eq).1

def read : Word → Word → Key Char
  | [],_ => id
  | _ :: _,[] => id
  | a :: s,c :: w => fun x => if a = x then c else read s w x

theorem readBack (s : Word) (g : Key Char) (a : Char) (ha : a ∈ s) : read s (s.map g) a = g a := by
  induction s with
  | nil => contradiction
  | cons c s ih =>
    simp only [List.map_cons,read]
    split
    next eq => rw [eq]
    next ne => exact ih (List.mem_cons.mp ha |>.resolve_left (Ne.symm ne))

namespace Board

variable {b : Board} {alphabet : Word} {g : Key Char}

instance (b : Board) (g : Key Char) : Decidable (b.obeys g) := by unfold obeys; infer_instance
instance (b : Board) (g : Key Char) : Decidable (b.independent g) := by unfold independent; infer_instance

def keep (b : Board) (w : Word) :=
  let g := read b.repeaters w
  decide (b.obeys g ∧ b.independent g)

def listCore (b : Board) (alphabet : Word) :=
  (expand (b.repeaters.map (b.choices alphabet))).filter b.keep

theorem coreList (h : b.Valid alphabet) :
    Size (Draw b.repeaters (b.Core alphabet)) (b.listCore alphabet).length := by
  have unique : (expand (b.repeaters.map (b.choices alphabet))).Nodup := by
    apply expandNd
    intro d hd
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hd
    exact List.filter_sublist.nodup h.distinct
  refine ⟨_,List.filter_sublist.nodup unique,rfl,?_⟩
  intro w
  rw [List.mem_filter,expands h.distinctR]
  constructor
  · rintro ⟨⟨g,pal,rfl⟩,kept⟩
    let k := read b.repeaters (b.repeaters.map g)
    have eq : ∀ a ∈ b.repeaters, k a = g a := readBack _ _
    have ok : b.obeys k ∧ b.independent k := of_decide_eq_true kept
    exact ⟨k,⟨fun a ha => by rw [eq _ ha];exact pal _ ha,ok.1,ok.2⟩,List.map_congr_left eq⟩
  · rintro ⟨g,c,rfl⟩
    have same := c.agree (List.map_congr_left (readBack _ g))
    exact ⟨⟨g,c.palette,rfl⟩,decide_eq_true ⟨same.edges,same.spare⟩⟩

def count (b : Board) (alphabet : Word) :=
  (b.listCore alphabet).length * b.rest alphabet

theorem countExact (h : b.Valid alphabet) :
    Size (Draw b.text (b.Solves alphabet)) (b.count alphabet) :=
  factor h (coreList h)

end Board

end Zodiac.Counting
